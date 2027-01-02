.PHONY: fmt lint test lean pilot-emit pilot-build check-misc check-misc-fast check-stream \
	check-stream-fast check-common check-common-fast stream-scenario ci equiv equiv-stream equiv-common equiv-build \
	golden

# Lean may be unpacked under ~/.local/lean. It goes last: that directory also
# holds a clang without system headers, which must not shadow the real one.
export PATH := $(PATH):$(HOME)/.local/lean/bin

# The compilation database of the mpv build the pilot translates. The step
# that needs it is skipped, with a message, where the file does not exist.
MPV_COMPILE_COMMANDS ?= $(CURDIR)/../rmpv/formal/.mpv-build/compile_commands.json
MPV_BUILD = $(dir $(MPV_COMPILE_COMMANDS))
# misc/ and the helpers of common/common.c that misc/ and stream/ call (with
# what they call there): emitted, so a theorem that reaches one unfolds its
# definition and assumes nothing about it.
MISC_SELECT = --select misc/ --select common/common.c:mp_round_next_power_of_2 \
	--select common/common.c:mp_append_utf8_bstr --select common/common.c:mp_append_escaped_string
# The functions of misc/ (and the one of common/ they call) that stream/
# calls and that read misc/'s static objects, themselves or through a
# callee: emitted again beside stream/, their objects numbered after
# stream/'s own, so that a stream/ theorem links them over stream/'s memory.
# Each selection numbers its own static objects' blocks, and misc/'s "://"
# is the block that holds stream/'s "Icy-MetaInt". bstr_find reads none,
# but mp_is_url calls it: beside, it is a callee of mp_is_url's own
# selection, as in misc/, and the loop templates take such a callee and
# not one linked from another selection. bstrrchr reads none either:
# mp_parse_content_disposition calls it twice in one MPMAX, in an order C
# leaves open, and is emitted only where the order analysis reads its
# definition. mp_null_log is an object, not a function: stream_create_instance
# reads it where the caller asked for silence, and beside, its value is known.
STREAM_WITH = --with misc/path_utils.c:mp_is_url,mp_split_proto \
	--with misc/bstr.c:bstr_find,bstrrchr,bstr_xappend,bstr_xappend_asprintf,bstr_strip_linebreaks,bstr_decode_hex,bstr_sanitize_utf8_latin1 \
	--with misc/charset_conv.c:mp_charset_guess,mp_iconv_to_utf8 \
	--with common/common.c:mp_append_utf8_bstr --with common/tags.c:mp_tags_set_bstr \
	--with common/msg.c:mp_null_log --with common/av_common.c:mp_set_avdict,mp_avdict_print_unset
# common/ in full, and beside it, by the reasoning of STREAM_WITH, the
# functions of misc/ that common/ calls and that read misc/'s static objects,
# themselves or through a callee: the strings talloc and `assert` are given,
# the width tables, the random state. bstr_find and the two UTF-8 decoders
# read none, but mp_normalize_path and term_disp_width call them: beside, they
# are callees of those two's own selection, as in misc/. mp_msg_update_msglevels
# calls the functions that m_option_type_msglevels holds: beside, what the
# object holds is known, and the two functions of it that are called are their
# own definitions.
COMMON_WITH = --with misc/bstr.c:bstr_find,bstr_decode_utf8,bstr_xappend,bstr_xappend_asprintf,bstr_xappend_vasprintf \
	--with misc/codepoint_width.c:term_disp_width \
	--with misc/node.c:node_init,node_array_add,node_map_add_double,node_map_add_string \
	--with misc/path_utils.c:mp_normalize_path,mp_path_strip_trailing_separator \
	--with misc/random.c:mp_rand_in_range32 \
	--with options/m_option.c:m_option_type_msglevels,copy_str_list,free_str_list
CHECK_ARGS = check --compile-commands "$(MPV_COMPILE_COMMANDS)" $(MISC_SELECT) --name Misc \
	--cflags-file "$(MPV_BUILD)harness.rsp" --link-file "$(MPV_BUILD)harness-link.rsp"
CHECK_STREAM_ARGS = check --compile-commands "$(MPV_COMPILE_COMMANDS)" --select stream/ \
	--with misc/ --with common/common.c:mp_round_next_power_of_2 \
	--with common/common.c:mp_append_utf8_bstr --with common/common.c:mp_append_escaped_string \
	--with common/tags.c:mp_tags_set_bstr --with common/av_common.c:mp_set_avdict,mp_avdict_print_unset \
	--name Stream \
	--cflags-file "$(MPV_BUILD)harness.rsp" --link-file "$(MPV_BUILD)harness-link.rsp"
# The functions of the last four lines are what common/ calls in other folders
# and the check has no model of: they are emitted beside it, not checked here.
CHECK_COMMON_ARGS = check --compile-commands "$(MPV_COMPILE_COMMANDS)" --select common/ \
	--name Common --cflags-file "$(MPV_BUILD)harness.rsp" --link-file "$(MPV_BUILD)harness-link.rsp" \
	--with misc/ --with stream/stream_file.c:mp_file_url_to_filename \
	--with options/m_option.c:m_option_type_msglevels,copy_str_list,free_str_list,format_file_size \
	--with options/path.c:mp_get_user_path \
	--with demux/demux.c:stream_type_name

fmt:
	cargo fmt --all
	taplo fmt

# full-lint's gates, without the two that run the tests, and the one check it
# does not have.
lint:
	./gates format lint doc cognitive file-length hygiene
	taplo fmt --check

test:
	cargo test --all-features --locked

# Writes tests/fixtures/golden again, after a change to the output that is meant.
golden:
	ACHATES_GOLDEN=write cargo test --locked -- golden_tests committed_files a_report_says

lean:
	cd lean && lake build --wfail

# Emits misc/, stream/ and common/ again and fails if a result differs from what is
# committed.
pilot-emit:
	@if [ -f "$(MPV_COMPILE_COMMANDS)" ]; then \
		cargo run --locked --quiet -- emit --compile-commands "$(MPV_COMPILE_COMMANDS)" \
			$(MISC_SELECT) --out pilot/misc --name Misc > pilot/misc/summary.txt \
		&& cargo run --locked --quiet -- emit --compile-commands "$(MPV_COMPILE_COMMANDS)" \
			--select stream/ $(STREAM_WITH) --out pilot/stream --name Stream > pilot/stream/summary.txt \
		&& cargo run --locked --quiet -- emit --compile-commands "$(MPV_COMPILE_COMMANDS)" \
			--select common/ $(COMMON_WITH) --out pilot/common --name Common > pilot/common/summary.txt \
		&& git status --short -- pilot/misc pilot/stream pilot/common \
		&& test -z "$$(git status --porcelain -- pilot/misc pilot/stream pilot/common)"; \
	else \
		echo "pilot-emit skipped: $(MPV_COMPILE_COMMANDS) not found (set MPV_COMPILE_COMMANDS)"; \
	fi

pilot-build:
	cd pilot/misc && lake build --wfail
	cd pilot/misc-checks && lake build --wfail
	cd pilot/stream && lake build --wfail
	cd pilot/stream-checks && lake build --wfail
	cd pilot/common && lake build --wfail

# Every emitted function of misc/ against the compiled mpv C, with planted
# bugs; writes pilot/misc/check.json. About an hour on four cores.
check-misc:
	cargo run --locked --release --quiet -- $(CHECK_ARGS) --work target/check-misc \
		--json pilot/misc/check.json > pilot/misc/check.txt

# A few functions of each kind, with fewer inputs, for every CI run. The
# whole report is printed when the check fails, a disagreement included.
check-misc-fast:
	@if [ -f "$(MPV_COMPILE_COMMANDS)" ]; then \
		cargo run --locked --release --quiet -- $(CHECK_ARGS) --work target/check-fast \
			--count 2000 --mutants 8 --function bstrcmp --function bstr_split_tok \
			--function mp_rand_in_range32 --function bstrdup0 --function mp_isspace \
			--function bstr_decode_utf8 --function mp_log2 \
			--function mp_round_next_power_of_2 > target/check-fast.txt \
			|| { cat target/check-fast.txt; exit 1; }; \
		tail -n 4 target/check-fast.txt; \
	else \
		echo "check-misc-fast skipped: $(MPV_COMPILE_COMMANDS) not found (set MPV_COMPILE_COMMANDS)"; \
	fi

# Every emitted function of stream/ against the compiled mpv C, with planted
# bugs; writes pilot/stream/check.json. misc/ is emitted beside it, so that
# what stream/ calls there (bstr_*, mp_split_proto) is the emitted definition
# and needs no model. Every file whose functions store the stream's
# callbacks also has its callbacks called through stream.c. 2,000 inputs and
# up to 8 planted bugs per function: about 17 minutes on four shared cores, of
# which about 6 minutes build the Lean driver of some 144 functions.
check-stream:
	cargo run --locked --release --quiet -- $(CHECK_STREAM_ARGS) --work target/check-stream \
		--count 2000 --mutants 8 --json pilot/stream/check.json > pilot/stream/check.txt

# A few functions of each kind for every CI run; stream_read_partial is also
# called on a stream of each file that stores its own callbacks.
check-stream-fast:
	@if [ -f "$(MPV_COMPILE_COMMANDS)" ]; then \
		cargo run --locked --release --quiet -- $(CHECK_STREAM_ARGS) \
			--work target/check-stream-fast --count 2000 --mutants 8 \
			--function mp_url_unescape --function mp_url_escape --function check_origin \
			--function mp_icy_reset --function mp_icy_active --function combine_origin \
			--function ring_copy --function stream_read_partial --function stream_seek_skip \
			--function stream_skip_bom --function bs_fill_buffer \
			--function stream_bstr_open2 --function normalize_url --function bstrdup \
			--function stream_create_instance --function mp_parse_icy_metadata \
			--function parse_slice_range \
			> target/check-stream-fast.txt \
			|| { cat target/check-stream-fast.txt; exit 1; }; \
		tail -n 4 target/check-stream-fast.txt; \
	else \
		echo "check-stream-fast skipped: $(MPV_COMPILE_COMMANDS) not found (set MPV_COMPILE_COMMANDS)"; \
	fi

# Every emitted function of common/, in the same way; writes
# pilot/common/check.json.
check-common:
	cargo run --locked --release --quiet -- $(CHECK_COMMON_ARGS) --work target/check-common \
		--count 2000 --mutants 8 --json pilot/common/check.json > pilot/common/check.txt

# A few functions of each kind for every CI run: on text, on tags, on a
# playlist, on the log with what it writes to the terminal, on the statistics.
check-common-fast:
	@if [ -f "$(MPV_COMPILE_COMMANDS)" ]; then \
		cargo run --locked --release --quiet -- $(CHECK_COMMON_ARGS) \
			--work target/check-common-fast --count 1000 --mutants 8 \
			--function mp_select_decoders --function mp_format_time_fmt --function mp_append_utf8_bstr \
			--function mp_tags_set_bstr --function mp_tags_filtered --function playlist_remove \
			--function playlist_unshuffle --function playlist_entry_new --function mp_msg_va \
			--function write_term_msg --function mp_msg_log_buffer_read \
			--function stats_global_query --function stats_event \
			> target/check-common-fast.txt \
			|| { cat target/check-common-fast.txt; exit 1; }; \
		tail -n 4 target/check-common-fast.txt; \
	else \
		echo "check-common-fast skipped: $(MPV_COMPILE_COMMANDS) not found (set MPV_COMPILE_COMMANDS)"; \
	fi

# Runs pilot/stream-checks/scenario.c, the steps StreamChecks.lean takes on a
# live `struct stream`, with mpv's compiled C, and fails if what it prints is
# not the text in StreamChecks/Expected.lean that the Lean build compares with.
EXPECTED = pilot/stream-checks/StreamChecks/Expected.lean
stream-scenario:
	@if [ -f "$(MPV_BUILD)harness.rsp" ]; then \
		mkdir -p target/stream-scenario \
		&& (cd "$(MPV_BUILD)" && cc @harness.rsp -w "$(CURDIR)/pilot/stream-checks/scenario.c" \
			@harness-link.rsp -o "$(CURDIR)/target/stream-scenario/scenario") \
		&& { sed -n '1,/^def /p' $(EXPECTED); printf '  "'; target/stream-scenario/scenario; \
			printf '"\n'; } > target/stream-scenario/Expected.lean \
		&& diff target/stream-scenario/Expected.lean $(EXPECTED); \
	else \
		echo "stream-scenario skipped: $(MPV_BUILD)harness.rsp not found (set MPV_COMPILE_COMMANDS)"; \
	fi

ci: lint test lean pilot-emit pilot-build check-misc-fast check-stream-fast check-common-fast stream-scenario

# The equality theorems between mpv's misc/ in Lean (pilot/misc) and the rmpv
# port's Aeneas output. Not part of `ci`: the bridge project builds the
# Mathlib-based Aeneas side, about 4 minutes from clean on 4 cores. The proof
# search starts each theorem at the tier predicted from its shape, gives it at
# most two tries, and runs the tries in a pool of 4 Lean processes; from an
# empty cache it takes about 14 minutes, and the build of the proofs about 6
# more. equiv/tiers.json caches each outcome under a key of everything it
# depends on, so with nothing changed the run takes about 20 seconds, and a
# change searches again only the theorems that reach it. equiv-build then
# rechecks every proof and its axioms. equiv/README.md says how to set up the
# Lake packages.
RMPV ?= $(CURDIR)/../rmpv
RMPV_LEAN ?= $(RMPV)/pilot/misc-lean/MiscRec/RmpvMisc.lean
RMPV_STREAM_LEAN ?= $(RMPV)/pilot/stream-lean/StreamRec/RmpvStream.lean
RMPV_COMMON_LEAN ?= $(RMPV)/pilot/common-lean/CommonRec/RmpvCommon.lean

equiv:
	@if [ -f "$(MPV_COMPILE_COMMANDS)" ] && [ -f "$(RMPV_LEAN)" ]; then \
		cargo run --locked --quiet -- equiv --compile-commands "$(MPV_COMPILE_COMMANDS)" \
			$(MISC_SELECT) --c-project pilot/misc --rust-lean "$(RMPV_LEAN)" \
			--lake-dir equiv --prove > equiv/summary.txt \
		&& $(MAKE) equiv-build; \
	else \
		echo "equiv skipped: needs $(MPV_COMPILE_COMMANDS) and $(RMPV_LEAN)"; \
	fi

# The same for mpv's stream/ (pilot/stream) and its port, into equiv/stream.
# Run `make equiv` first: a stream/ theorem about a misc/ function is proved by
# the misc/ theorem.
equiv-stream:
	@if [ -f "$(MPV_COMPILE_COMMANDS)" ] && [ -f "$(RMPV_STREAM_LEAN)" ]; then \
		cargo run --locked --quiet -- equiv --compile-commands "$(MPV_COMPILE_COMMANDS)" \
			--select stream/ $(STREAM_WITH) --c-project pilot/stream --rust-lean "$(RMPV_STREAM_LEAN)" \
			--lake-dir equiv --out equiv/stream --prove > equiv/stream/summary.txt \
		&& $(MAKE) equiv-build; \
	else \
		echo "equiv-stream skipped: needs $(MPV_COMPILE_COMMANDS) and $(RMPV_STREAM_LEAN)"; \
	fi

# The same for mpv's common/ (pilot/common) and its port, into equiv/common.
# Run `make equiv` first, for the same reason.
equiv-common:
	@if [ -f "$(MPV_COMPILE_COMMANDS)" ] && [ -f "$(RMPV_COMMON_LEAN)" ]; then \
		mkdir -p equiv/common \
		&& cargo run --locked --quiet -- equiv --compile-commands "$(MPV_COMPILE_COMMANDS)" \
			--select common/ $(COMMON_WITH) --c-project pilot/common --rust-lean "$(RMPV_COMMON_LEAN)" \
			--lake-dir equiv --out equiv/common --prove > equiv/common/summary.txt \
		&& $(MAKE) equiv-build; \
	else \
		echo "equiv-common skipped: needs $(MPV_COMPILE_COMMANDS) and $(RMPV_COMMON_LEAN)"; \
	fi

# Checks the committed proofs (equiv/Equiv/Proved, equiv/stream/StreamEquiv/Proved,
# equiv/common/CommonEquiv/Proved)
# and their axioms without running the search.
equiv-build:
	cd equiv && lake build

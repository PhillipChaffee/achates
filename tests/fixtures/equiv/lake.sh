#!/bin/sh
# Stands in for lake in the tests of `achates equiv --prove`. It answers
# what achates asks; each theorem's outcome follows from its name and the
# tier in the file name.
if [ "$1" = build ]; then
	if [ -n "$FAKE_BUILD_FAILS" ]; then
		echo "error: unknown module" >&2
		exit 1
	fi
	exit 0
fi
if [ "$3" = --version ]; then
	echo "Lean (version 4.36.0, test)"
	exit 0
fi
f=$4
name=$(sed -n 's/^#print axioms Equiv\.Gen\.//p' "$f")
line=$(grep -n '^theorem' "$f" | head -n 1 | cut -d: -f1)
tier=${f##*_T}
tier=${tier%.lean}
heartbeats() {
	printf '{"severity":"information","data":"heartbeats used: %s"}\n' "$1"
}
axioms() {
	printf '{"severity":"information","data":"%s"}\n' "'Equiv.Gen.$name' depends on axioms: [$1]"
}
error() {
	printf '{"severity":"error","pos":{"line":%s},"data":"%s"}\n' "$1" "$2"
}
if [ -n "$FAKE_OUTSIDE" ]; then
	error 1 "unknown package 'Equiv'"
	exit 1
fi
case "$name:$tier" in
add_one:*)
	heartbeats 100
	axioms propext
	;;
pick:1) error "$line" 'unsolved goals\nx : I32\n⊢ rmpv_misc.fix.pick_loop x = y' ;;
pick:*)
	heartbeats 200
	axioms "propext, Quot.sound"
	;;
is_small:*) error "$line" "type mismatch" ;;
low_byte:*) axioms "propext, sorryAx" ;;
twice_plus:*) heartbeats 999999999999 ;;
sum_to:*) exit 137 ;;
*) error "$line" "(deterministic) timeout at \`whnf\`, maximum number of heartbeats (400000) has been reached" ;;
esac

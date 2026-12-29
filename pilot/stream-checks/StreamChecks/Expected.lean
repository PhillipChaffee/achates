/-! What `scenario.c` prints when run against mpv's compiled C;
`make stream-scenario` fails if it prints anything else. -/
def StreamChecks.expected : String :=
  "layout 224 144 64 176 192 196 208 152
open 1
resize 1
seekable 1
flags 2
mask 15
size 36
read5 5 246242507
tell 5
peek 11
read_peek 8 959071327
tell_after_peek 5
seek_back 1
char 50
partial 4 8035657
read20 20 950137394
cursors 0 0 0
rest 9 294694160
eof 1
tell_end 36
unbuffered 36
dropped 0 0 0 0
origin 12 0 12 0
"

#!/bin/sh
# build wrapper: TEMP must not be the 8.3 default on this machine
export TEMP='D:\DevTools\tmp' TMP='D:\DevTools\tmp'
exec "/c/Users/BA SANG/.elan/bin/lake.exe" "$@"

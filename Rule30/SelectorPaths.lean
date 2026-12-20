import Rule30.Selector

namespace Rule30.Selector
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Field.Write
open TwentyThree.ArrayBit.Parallel.Ripple (history)
set_option maxHeartbeats 20000000
set_option maxRecDepth 15000
set_option Elab.async false
set_option exponentiation.threshold 2048

variable {x y s : Tape} {n i j k : Nat} {b c d : Bool}

private theorem path0 : Works (digits "20212121212") (digits "20021222120") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem path1 : Works (digits "20021222120") (digits "200202020") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem path2 : Works (digits "200202020") (digits "2002020002") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem path3 : Works (digits "2002020002") (digits "20212122") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem path4 : Works (digits "20212122") (digits "2002122121") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem path5 : Works (digits "2002122121") (digits "20020200") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem path6 : Works (digits "20020200") (digits "202121") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem path7 : Works (digits "202121") (digits "1220") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem path8 : Works (digits "1220") (digits "200212200020") [false] 0 := by
  apply Field.single
  decide +kernel

private theorem path9 : Works (digits "200202012221212") (digits "2002020001") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem path10 : Works (digits "2002020001") (digits "20212121") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem path11 : Works (digits "20212121") (digits "20021222") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem path12 : Works (digits "20021222") (digits "20020") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem path13 : Works (digits "20020") (digits "20020200") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem path14 : Works (digits "200212200020") (digits "20020201222") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem path15 : Works (digits "2001220122012") (digits "200212201221") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem path16 : Works (digits "200212201221") (digits "200212200") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem path17 : Works (digits "200212200") (digits "200212200") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem path18 : Works (digits "200212200") (digits "20020") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem path19 : Works (digits "2002020012120") (digits "200202001") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem path20 : Works (digits "200202001") (digits "20212121") [false] 1 := by
  apply Field.single
  decide +kernel

theorem fast_path (d c : Bool) :
    Works (Write.endWord d c) (register (!c && !d)) fastTail 8 := by
  cases d <;> cases c
  · exact path0.follow (path1.follow (path2.follow (path3.follow (path4.follow (path5.follow (path6.follow (path7.follow (path8))))))))
  · exact path9.follow (path10.follow (path11.follow (path12.follow (path13.follow (path6.follow (path7.follow (path8.follow (path14))))))))
  · exact path15.follow (path16.follow (path17.follow (path18.follow (path13.follow (path6.follow (path7.follow (path8.follow (path14))))))))
  · exact path19.follow (path20.follow (path11.follow (path12.follow (path13.follow (path6.follow (path7.follow (path8.follow (path14))))))))
private theorem path21 : Works (digits "202121212121212") (digits "2002122212012202") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem path22 : Works (digits "2002122212012202") (digits "21201") [true] 2 := by
  apply Field.single
  decide +kernel

private theorem path23 : Works (digits "21201") (digits "2002122012212002") [false] 0 := by
  apply Field.single
  decide +kernel

private theorem path24 : Works (digits "2002122012212002") (digits "202121") [true] 2 := by
  apply Field.single
  decide +kernel

private theorem path25 : Works (digits "1220") (digits "20021220002") [false] 0 := by
  apply Field.single
  decide +kernel

private theorem path26 : Works (digits "20021220002") (digits "20021220002") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem path27 : Works (digits "20021220002") (digits "20020201") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem path28 : Works (digits "20020201") (digits "202121") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem path29 : Works (digits "2002020122212122") (digits "200202000") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem path30 : Works (digits "200202000") (digits "2002020001") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem path31 : Works (digits "20212121") (digits "20021222120") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem path32 : Works (digits "20021222120") (digits "20020202") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem path33 : Works (digits "20020202") (digits "2021220") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem path34 : Works (digits "2021220") (digits "200212121") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem path35 : Works (digits "200212121") (digits "20020202") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem path36 : Works (digits "20020202") (digits "202122") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem path37 : Works (digits "202122") (digits "1222") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem path38 : Works (digits "1222") (digits "200212200020") [false] 0 := by
  apply Field.single
  decide +kernel

private theorem path39 : Works (digits "200122012201220") (digits "2002122012212002") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem path40 : Works (digits "1220") (digits "1222") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem path41 : Works (digits "1222") (digits "200212200") [false] 0 := by
  apply Field.single
  decide +kernel

private theorem path42 : Works (digits "200202001212000") (digits "200202001") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem path43 : Works (digits "200202001") (digits "200202001") [true] 1 := by
  apply Field.single
  decide +kernel

theorem slow_path (d c : Bool) :
    Works (finish d c) (register (c || !d)) slowTail 10 := by
  cases d <;> cases c
  · exact path21.follow (path22.follow (path23.follow (path24.follow (path7.follow (path25.follow (path26.follow (path27.follow (path28.follow (path7.follow (path8))))))))))
  · exact path29.follow (path30.follow (path10.follow (path31.follow (path32.follow (path33.follow (path34.follow (path35.follow (path36.follow (path37.follow (path38))))))))))
  · exact path39.follow (path24.follow (path7.follow (path40.follow (path41.follow (path18.follow (path13.follow (path6.follow (path7.follow (path8.follow (path14))))))))))
  · exact path42.follow (path43.follow (path20.follow (path31.follow (path32.follow (path33.follow (path34.follow (path35.follow (path36.follow (path37.follow (path38))))))))))

end Rule30.Selector

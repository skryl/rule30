import Rule30.CompassBellReflectCycle

/-!
Six command blocks. The four free bits in each block are arbitrary.
There can be no mark on the original tape and only the final block
writes E. The other appends generate an arbitrary word of U and D.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect

inductive Shape : Bits → Prop where
  | last (a b c d : Bool) : Shape [a,b,false,c,d,true]
  | more (a b c d : Bool) {w : Bits} : Shape w →
      Shape (a::b::false::c::d::false::w)

def send (b c d : Bool) : Bits :=
  (if b then [false] else []) ++ (if c then [true] else []) ++
    (if d then [false] else [])

def extract : Bits → Bits
  | _::b::_::c::d::_::w => send b c d ++ extract w
  | _ => []

theorem chunk (a b c d e : Bool) :
    Reads 0 [a,b,false,c,d,e] 0 (body (send b c d)++(if e then stop else [])) := by
  have p : Reads 0 [a,b,false] 3 (if b then gap else []) := by
    intro w
    cases a <;> cases b <;> refine .step ?_ (.step ?_ (.step ?_ ?_))
    all_goals simp [Mark,Rule30.Plan.Target.marked,target,CTS.next,program]
    all_goals exact .done _
  have q : Reads 3 [c,d,e] 0
      ((if c then unit else [])++(if d then gap else [])++(if e then stop else [])) := by
    intro w
    cases c <;> cases d <;> cases e <;> refine .step ?_ (.step ?_ (.step ?_ ?_))
    all_goals simp [Mark,Rule30.Plan.Target.marked,target,CTS.next,program,List.append_assoc]
    all_goals first | exact .done _ | exact (by decide : (4:Fin 6)≠2) | exact (by decide : (5:Fin 6)≠2)
  have u : body (send b c d)=(if b then gap else [])++(if c then unit else [])++
      (if d then gap else []) := by cases b <;> cases c <;> cases d <;> rfl
  rw [u]
  simpa only [List.append_assoc] using p.join q

theorem written {w : Bits} (h : Shape w) :
    Reads 0 w 0 (tagged (extract w)) := by
  induction h with
  | last a b c d =>
    rw [tagged,extract,show extract []=[] from rfl,List.append_nil]
    exact chunk a b c d true
  | more a b c d _ ih =>
    have g := (chunk a b c d false).join ih
    simpa only [Bool.false_eq_true,if_false,List.append_nil,tagged,extract,body,
      List.flatMap_append,List.append_assoc,List.cons_append,List.nil_append] using g

theorem generated {w : Bits} (h : Shape w) :
    Clear (start w) w.length (beginAt (extract w)) := (written h).whole

theorem verdict {w : Bits} (h : Shape w) :
    Reaches (start w) ↔ rank (extract w)≠0 :=
  (generated h).continue.trans (criterion _)

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect

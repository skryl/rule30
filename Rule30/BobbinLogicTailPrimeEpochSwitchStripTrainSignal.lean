import Rule30.BobbinLogicTailPrimeEpochSwitchStripTrainPacket

/-! The two phases of transmission, including the complete contents
of the destination's eastern storage at contact. -/
namespace Rule30.WriteChain.Strip.Head.Train

private theorem emitHead (s : Bool) (v : Word) :
    (march (signal s (unit++v))).take 3=signal s [] := by
  rw [march,List.take_drop,←forward_take]
  have k : (signal s (unit++v)).take (8+3+8)=signal s (unit++v.take 4) := rfl
  rw [k,←List.take_drop]
  exact certified (b:=signal s []) (by simp [unit,car,signal]) (checked (base s) v)

private theorem emitTail (s : Bool) (v : Word) :
    (march (signal s (unit++v))).drop 3=send v := by
  rw [march,List.drop_drop,update]
  exact flank (signal s (unit++v)) (pack (unit++v)) 3 2 rfl 8

private theorem triple (s : Bool) (x y : Word)
    (a : x.take 3=signal s []) (b : x.drop 3=y) : x=signal s y := by
  have c := List.take_append_drop 3 x
  rw [a,b] at c
  exact c.symm

private theorem pair (s : Bool) (x y : Word)
    (a : x.take 2=[s,false]) (b : x.drop 2=y) : x=s::false::y := by
  have c := List.take_append_drop 2 x
  rw [a,b] at c
  exact c.symm

theorem clear (s : Bool) (v : Word) :
    march (signal s (unit++v))=signal s (send v) :=
  triple s (march (signal s (unit++v))) (send v) (emitHead s v) (emitTail s v)

theorem travel (s : Bool) (v : Word) (m n : Nat) :
    path (signal s (line (m+n) v)) m=signal s (line n (mail v m)) := by
  induction m generalizing n with
  | zero => simp [path,line,mail]
  | succ m ih =>
    rw [show m+1+n=m+(n+1) by omega,path,ih,line,clear,traverse,mail]

theorem overwrite (s e d : Bool) (v : Word) :
    march (signal s (register e d++v))=(s ^^ e)::false::tail e d v := by
  have a : (march (signal s (register e d++v))).take 2=[s ^^ e,false] := by
    rw [march,List.take_drop,←forward_take]
    have k : (signal s (register e d++v)).take (8+2+8)=
        signal s (register e d++v.take 4) := rfl
    rw [k,←List.take_drop]
    exact certified (b:=[s ^^ e,false])
      (by simp [signal,register]) (checked (receive s e d) v)
  have b : (march (signal s (register e d++v))).drop 2=tail e d v := by
    rw [march,List.drop_drop,tail,update,List.drop_drop]
    exact flank (signal s (register e d++v)) (pack (unit++(register e d++v))) 2 13 rfl 8
  exact pair (s ^^ e) (march (signal s (register e d++v))) (tail e d v) a b

theorem contactStore (s e d : Bool) (v : Word) (n : Nat) :
    path (signal s (line n (register e d++v))) (n+1)=
      (s ^^ e)::false::store e d v (n+1) := by
  have a := travel s (register e d++v) n 0
  rw [Nat.add_zero,line] at a
  rw [path,a,runningStore,overwrite,store]

theorem payload (s e d : Bool) (v : Word) (n : Nat) :
    (path (signal s (line n (register e d++v))) (n+1)).take 4=
      encoded s e (result e d n) := by
  rw [contactStore,store]
  have g := emits e (result e d n) (store e d v n)
  have p := List.take_append_drop 13 (send (register e (result e d n)++store e d v n))
  rw [g] at p
  rw [tail,←p]
  rfl

end Rule30.WriteChain.Strip.Head.Train

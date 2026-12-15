import Rule30.TagRelayPermitExperiment

/-! One register generates 01 behind an older 1. Two turns later the
generated zero blocks the same appendant with the second 1 still waiting.
Either permit can be reversed, on any repetition, with no other edit. -/
namespace Rule30.TagRelay.Permit.Echo
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Queue (tape)
open HiddenTile.Ivy.Fifo (table line takeOne)

def schedule : CTS.Program :=
  ⟨8,by decide,fun i => [[true,true],[false,true],[],[false,true],[true],
    [true,true,true],[],[]][i.val]!⟩

def index (j : Nat) : Value := [0,2,1,6,0,0,3,2][j%8]!
def cut (n : Nat) (b : Bool) := 8*n + (if b then 1 else 3)
def lag (b : Bool) := if b then 1 else 4
def stop (n : Nat) (b : Bool) := 8*n + (if b then 3 else 8)
def remains (b : Bool) (j : Nat) : Value :=
  (if b then [0] else [1,7,2,0])[j]?.getD 4

theorem phase (k : Nat) : table schedule k=table schedule (k%8) := by
  apply congrArg schedule.rules
  apply Fin.ext
  change k%8=(k%8)%8
  omega

theorem step (k : Nat) :
    takeOne (table schedule k) (tape (index k))=tape (index (k+1)) := by
  have h : ∀j : Fin 8,takeOne (table schedule j.val) (tape (index j.val))=
      tape (index (j.val+1)) := by decide +kernel
  rw [phase k]
  simpa only [index,Nat.mod_mod,show (k%8+1)%8=(k+1)%8 by omega] using h ⟨k%8,by omega⟩

theorem loop (k : Nat) : line schedule [true] k=tape (index k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Ivy.Fifo.tick,ih,step]

theorem fits : Queue.Fits schedule [true] := by
  intro k
  rw [loop,Queue.fits,Queue.tape.round]

theorem live (k : Nat) : line schedule [true] k≠[] := by
  rw [loop,index]
  exact (by decide : ∀j : Fin 8,tape [0,2,1,6,0,0,3,2][j.val]!≠[]) ⟨k%8,by omega⟩

theorem visits (n : Nat) (b : Bool) :
    line schedule [true] (cut n b)=[b,true] ∧ table schedule (cut n b)=[false,true] ∧
    line schedule [true] (cut n b+1)=(if b then [true,false,true] else [true]) := by
  rw [loop,phase (cut n b),loop]
  cases b <;> simp only [cut,index,Bool.false_eq_true,if_true,if_false,
    show (8*n+1)%8=1 by omega,show (8*n+3)%8=3 by omega,
    show (8*n+1+1)%8=2 by omega,show (8*n+3+1)%8=4 by omega] <;> decide

theorem exhausted (b : Bool) (j : Nat) : tape (remains b j)=[] ↔ lag b≤j := by
  by_cases l : j<4
  · exact (by decide : ∀q : Bool,∀a : Fin 4,tape (remains q a.val)=[] ↔ lag q≤a.val) b ⟨j,l⟩
  have a : lag b≤j := by cases b <;> simp [lag] <;> omega
  rw [remains,List.getElem?_eq_none (by cases b <;> simp <;> omega)]
  exact iff_of_true rfl a

theorem sequel (n : Nat) (b : Bool) (j : Nat) :
    takeOne (table schedule (cut n b+1+j)) (tape (remains b j))=tape (remains b (j+1)) := by
  by_cases l : j<4
  · have h : ∀q : Bool,∀u : Fin 4, takeOne (table schedule ((cut 0 q+1+u.val)%8))
        (tape (remains q u.val))=tape (remains q (u.val+1)) := by decide +kernel
    rw [phase,show (cut n b+1+j)%8=(cut 0 b+1+j)%8 by unfold cut;omega]
    exact h b ⟨j,l⟩
  have a : lag b≤j := by cases b <;> simp [lag] <;> omega
  rw [(exhausted b _).mpr a,(exhausted b _).mpr (by omega)]
  rfl

theorem follows (n : Nat) (b : Bool) (j : Nat) :
    diagnostic schedule [true] (cut n b) (!b) (cut n b+1+j)=tape (remains b j) := by
  induction j with
  | zero =>
    obtain ⟨a,d,_⟩ := visits n b
    rw [Nat.add_zero,diagnostic.at,a,d]
    cases b <;> rfl
  | succ j ih =>
    rw [←Nat.add_assoc,diagnostic,if_neg (by omega),ih,sequel]

theorem capacity (n : Nat) (b : Bool) : Bounded schedule [true] (cut n b) (!b) := by
  intro j
  by_cases l : j≤cut n b
  · rw [diagnostic.before _ _ _ _ l]
    exact fits j
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show cut n b+1≤j by omega)
  rw [follows,Queue.fits,Queue.tape.round]

theorem empties (n : Nat) (b : Bool) (j : Nat) :
    diagnostic schedule [true] (cut n b) (!b) j=[] ↔ stop n b≤j := by
  by_cases l : j≤cut n b
  · rw [diagnostic.before _ _ _ _ l]
    have e : j<stop n b := by cases b <;> simp [cut,stop] at * <;> omega
    exact iff_of_false (live j) (by omega)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show cut n b+1≤j by omega)
  rw [follows,exhausted]
  cases b <;> simp [lag,stop,cut] <;> omega

/-- The two cells holding the issued 01 become a new permit and a
still-pending one. The head and permit have opposite polarities. -/
theorem feedback {x : Row} (h : Loaded x schedule [true]) (n : Nat) :
    pin x (8*n+1)=true ∧
    run x (period*(8*n+2)) 6=false ∧ run x (period*(8*n+2)) 7=true ∧
    run x (period*(8*n+3)) 4=true ∧ run x (period*(8*n+3)) 6=true ∧
    pin x (8*n+3)=false ∧ run x (period*(8*n+4)) 6=false := by
  have p := (h.gate fits (8*n+1)).1
  have q := (h.gate fits (8*n+3)).1
  have a := h.raw fits (8*n+2)
  have b := h.raw fits (8*n+3)
  have c := h.raw fits (8*n+4)
  simp only [loop,index,show (8*n+1)%8=1 by omega,show (8*n+2)%8=2 by omega,
    show (8*n+3)%8=3 by omega,show (8*n+4)%8=4 by omega] at p q a b c
  exact ⟨p,a.2.1,a.2.2,b.1,b.2.1,q,c.2.1⟩

theorem experiment :
    ∃x : Row, Loaded x schedule [true] ∧ ¬detector.eventually x ∧
      (∀t,run x (t+556296) sensor=run x t sensor) ∧
      ∀n b,let j := cut n b
        pin x j=b ∧ line schedule [true] j=[b,true] ∧ table schedule j=[false,true] ∧
        (∀u,edited x j (!b) (date j) u≠run x (date j) u ↔ u=3379) ∧
        run x (period*(j+1)) 7=b ∧ edited x j (!b) (period*(j+1)) 7=(!b) ∧
        (∀t,detector.fires (edited x j (!b) t) ↔ ∃k,t=anchor k ∧ stop n b≤k) ∧
        (∀t,heard (edited x j (!b)) t ↔ ∃k,t=anchor k ∧ stop n b≤k) ∧
        (∀t,edited x j (!b) t sensor≠run x t sensor ↔ ∃k,t=mark k ∧ stop n b≤k) := by
  obtain ⟨e,_,g⟩ := installation schedule
  have h := g [true]
  refine ⟨_,h,?_,h.forever fits live,fun n b => ?_⟩
  · rintro ⟨t,a⟩
    obtain ⟨k,_,z⟩ := (h.spatial fits t).mp a
    exact live k z
  obtain ⟨a,d,c⟩ := visits n b
  have w := (h.gate fits (cut n b)).1
  rw [a] at w
  change pin (e.row [true]) (cut n b)=b at w
  have r := (h.raw fits (cut n b+1)).2.2
  rw [c] at r
  have u := (h.editedRaw fits (capacity n b) (cut n b+1)).2.2
  rw [show cut n b+1=cut n b+1+0 by omega,follows] at u
  refine ⟨w,a,d,?_,?_,?_,fun t => ?_,fun t => ?_,fun t => ?_⟩
  · simpa only [w] using one (e.row [true]) (cut n b)
  · cases b <;> exact r
  · cases b <;> exact u
  · simp only [h.spatialEdit fits (capacity n b),empties]
  · simp only [h.verticalEdit fits (capacity n b),empties]
  simp only [h.losses fits (capacity n b) live,empties]

end Rule30.TagRelay.Permit.Echo

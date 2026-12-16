import Rule30.FlareLookoutRoute

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Lookout
open Center.Reverse (word short crop)
open Center (word_bit)
set_option Elab.async false

variable {x : Row} {t : Nat}

theorem decode (x : Row) : readOp (word x 103 11)=choose x := by
  rw [readOp,word_bit _ _ (by decide),word_bit _ _ (by decide),
    word_bit _ _ (by decide),word_bit _ _ (by decide),word_bit _ _ (by decide)]
  rfl

theorem beginRoute (h : Ready x) : Band x 103 141 11 (route (choose x) 0) := by
  have q : word x 103 11%512=word x 103 9 := by
    rw [←crop x 103 9,←crop x 103 10,show 10+1=11 from rfl];omega
  have f := inlet ⟨word x 103 11,short x 103 11⟩
  dsimp only at f
  rw [q,decode] at f
  exact ⟨h.1,f h.2⟩

theorem through (h : Ready x) (l : t≤11) :
    Band (run x t) 103 (141+39*↑t) 11 (route (choose x) t) := by
  induction t with
  | zero => exact beginRoute h
  | succ t ih =>
    have z := (ih (by omega)).next (fixed (by decide) (viable (choose x) ⟨t,by omega⟩))
    rw [show back false=0 from rfl,Int.sub_zero,Int.sub_zero,
      show (141:Int)+39*↑t+39=141+39*↑(t+1:Nat) by omega] at z
    exact z

theorem applyOp (h : Ready x) : run x 11 107=choose x := by
  have d := outlet (choose x) ⟨word (run x 11) 103 11,short (run x 11) 103 11⟩
    (through h (Nat.le_refl 11)).2
  dsimp only at d
  rw [word_bit _ _ (by decide)] at d
  exact d

theorem when (h : Ready x) {k : Nat} (g : waiting x k) :
    releaseAt x k ↔ choose (run x (11*k))=true := by
  rw [releaseAt,fired,Nat.mul_succ,run_add,applyOp (again h g)]

theorem branch (h : Ready x) {k : Nat} (g : waiting x k) :
    let y := run x (11*k)
    (choose y=true → Column.initialPair x (11*k+214)) ∧
    (choose y=false → Ready (run y 11)) := by
  dsimp only
  refine ⟨fun b => clock h g ((when h g).mpr b),fun b => reset (again h g) ?_⟩
  rw [fired,applyOp (again h g),b]
  decide

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Lookout

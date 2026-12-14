import Rule30.WatchHeadSlotsReturn

/-!
A separate experiment reverses the bit physically written at the
allocated ray. All rays strictly above it have their original
trajectories. The next allocation now stops here instead of reaching
the farther free slot. This proof does not assume the edited row is
another valid encoding.
-/
namespace Rule30.HeadSlots
open HeadContact
open HeadRates (shift)
open Ruler (frame same add)

def toggle (x : Row) (i : Int) : Row := fun k => if k=i then !x k else x k

theorem above (x : Row) (j : Int) (t : Nat) (i : Int) (h : j<i) :
    frame (toggle x j) t i=frame x t i := by
  apply same (a:=j+1) _ t i (by omega)
  intro k hk
  rw [toggle,if_neg (by omega)]

theorem restrict {x : Row} {j : Int} (a : ready x) (l : j<28) : ready (toggle x j) := by
  constructor
  · intro i u v
    rw [toggle,if_neg (by omega)]
    exact a.1 i u v
  intro i hi
  rw [toggle,if_neg (by omega)]
  exact a.2 i hi

variable {x : Row} {r n : Nat} {s : State}

theorem Engine.switch (h : Engine x r n s) :
    let y := shift x r
    let a := frame y 46
    let b := frame (toggle y 27) 46
    b 25=(!a 25) ∧ b 26=(!a 26) := by
  have p := block h.panel.1
  have q := block (restrict (j:=27) h.panel.1 (by decide))
  dsimp only
  rw [q.left,q.right,p.left,p.right]
  simp [toggle]

theorem Engine.reply (h : Engine x r n s) (e : s.gap=0) :
    let y := frame (shift x r) 46
    let a := frame y 46
    let b := frame (toggle y 25) 46
    y 25=decide (free s.slots=1) ∧ a 24=y 24 ∧
      b 24=(!a 24) ∧ b 26=a 26 ∧ b 27=a 27 := by
  have w := h.step.panel.1
  rw [show s.ticks=46 by simp [State.ticks,State.blocks,e],Int.natCast_add,←HeadEquity.cross] at w
  have p := block w
  have q := block (restrict (j:=25) w (by decide))
  obtain ⟨_,_,d,k,z⟩ := h.choice e
  dsimp only at d k z ⊢
  refine ⟨k,?_,?_,above _ _ _ _ (by decide),above _ _ _ _ (by decide)⟩
  · rw [p.reply,z,d]
    simp
  rw [q.reply,p.reply]
  simp [toggle,z]

theorem Engine.redirect (h : Engine x r n s) (e : s.gap=0) :
    let j := free s.slots
    let k := free (s.slots+2^j)
    let i := (train n).ray j
    let t := (train n).duration j
    let a := frame (shift x r) 46
    let y := frame a t
    let b := frame (toggle y i) (46*2^j-t)
    t≤46*2^j ∧ y i=false ∧
      hits n (frame a (46*2^j)) k ∧ hits n b j ∧ ¬visits n b k ∧
      ∀ u l,i<l → frame (toggle y i) u l=frame y u l := by
  let j := free s.slots
  let i := (train n).ray j
  let a := frame (shift x r) 46
  let t := (train n).duration j
  let y := frame a t
  let b := frame (toggle y i) (46*2^j-t)
  obtain ⟨g,_,f,_,_,v,_⟩ := h.reuse e
  have u : y i=false := f
  obtain ⟨m,z⟩ := index s.slots
  have p : a=(train n).phase (2^j*(2*m+1)) := by
    unfold a
    rw [h.exactRow,←one,show s.phase=s.slots by simp [State.phase,e],z]
  have w : (train n).Armed j a := by rw [p];exact (train n).armed j _
  have l : ∀ k>i,toggle y i k=y k := by intro k hk;rw [toggle,if_neg (by omega)]
  obtain ⟨d,c⟩ := w.transfer (y:=toggle y i) l
  have ab : readSlot n b j=true := by
    change readSlot n b j=_
    have o : toggle y i i=true := by rw [toggle,if_pos rfl,u];rfl
    exact c.trans o
  have pos := ((train n).bounds j).1
  refine ⟨((train n).timely j).2.1,u,v,⟨d.reaches,ab⟩,?_,fun t k a => above _ _ _ _ a⟩
  intro q
  exact Bool.noConfusion (ab.symm.trans (q _ (by omega) ((train n).increasing g)))

end Rule30.HeadSlots

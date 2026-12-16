import Rule30.PentaPulseRead

/-! Every high gives at least one bit. Near the end of a charged
sweep, the surviving original bits and the children together still
cover the original high count. -/
namespace Rule30.Penta.Pulse
set_option Elab.async false
open HiddenTile.Ivy.Fifo (line)
open ForwardLoom.Bobbin.Fifo (phase scan)

theorem count (p : Digit) (w : List Bool) : (scan p w).ones.length≤w.length := by
  induction w generalizing p with
  | nil => exact Nat.le_refl _
  | cons b w ih =>
    have a := ih (p+1)
    rw [scan,List.length_cons]
    cases b <;> simp [ForwardLoom.Bobbin.Fifo.pre] <;> omega

theorem charge (P v : Tape) (e : 0<P.length) : v.length ≤ (Binary.children P v).length := by
  induction v with
  | nil => exact Nat.le_refl _
  | cons r v ih =>
    have a : 0<(Binary.birth P r).length := by
      rw [←Tempo.price_eq,Tempo.price]
      split
      · omega
      split
      · decide
      split <;> decide
    rw [Binary.children,List.flatMap_cons,List.length_append,List.length_cons]
    unfold Binary.children at ih
    omega

theorem reserve {P v : Tape} {w : List Bool} {p : Digit} {B : Nat}
    (h : Tempo.Here P w p v B) (e : 0<P.length) (g : 7≤v.length) :
    v.length ≤ (line (Binary.source P) w (B-7)).length := by
  obtain ⟨t,a,rfl⟩ := h
  let u := line (Binary.source P) w t
  change scan (phase t) u = _ at a
  have c := count (phase t) u
  rw [a] at c
  change v.length≤u.length at c
  let r := u.length-7
  let x := u.take r
  let y := u.drop r
  have d : u=x++y := (List.take_append_drop r u).symm
  have l : x.length=r := by rw [show x=u.take r by rfl,List.length_take,Nat.min_eq_left (Nat.sub_le _ _)]
  have b : t+u.length-7=t+x.length := by unfold r at l;omega
  change v.length ≤ (line _ _ (t+u.length-7)).length
  rw [b,Binary.sweep d,List.length_append]
  rw [d,scan.append] at a
  have z := congrArg (fun s => s.ones.length) a
  simp only [ForwardLoom.Bobbin.Fifo.pre,List.length_append] at z
  have j := count (scan (phase t) x).write y
  have k := charge P (scan (phase t) x).ones e
  omega

theorem positive_tree {n : Nat} (e : 0<n) (k : Nat) : 0<Tempo.treeWidth n k := by
  induction k with
  | zero => exact e
  | succ k ih => rw [Tempo.treeWidth];omega

theorem positive_directory {α : Type} [DecidableEq α] (S : List α) (c : Controller α)
    (m : α → Bool) (d : Tempo.Double c) : 0<(Tempo.directory S c m).length := by
  rw [Tempo.directoryLen S c m d,Tempo.volume,Tempo.combined]
  have a : 0<Tempo.pageSize S false := by
    rw [Tempo.pageSize]
    apply positive_tree
    simp [Tempo.room,Tempo.F]
  omega

end Rule30.Penta.Pulse

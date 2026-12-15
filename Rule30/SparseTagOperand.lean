import Rule30.SparseTagMountLinear

/-!
One cell in each 8280-site packet of the first comparison is
an exact complement of its input bit. This identifies the tape
in the same data that feed the physical alarm.
-/
namespace Rule30.SparseTag.Shared

open HiddenTile

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem single (b : Bool) : (Balance.block b).testBit 153=b := by
  cases b <;> decide +kernel

def address (n i : Nat) := Curtain.slot (room n) i+153

theorem inBounds (n i : Nat) (l : i<n) :
    -70000*↑(band n)≤address n i ∧ address n i≤↑(edge n) := by
  have a := budget n
  have t := topAt n
  unfold address Curtain.slot Curtain.dock Curtain.entry edge
  unfold Curtain.top Curtain.size Curtain.budget at *
  omega


theorem exactBit {w : Bits} {x : Row} (h : Loaded w x) (i : Nat) (l : i<w.length) :
    x (address w.length i)= !w[i] := by
  let r := w.map (!·)
  have a : i<r.length := by rw [show r=w.map (!·) from rfl,List.length_map];exact l
  let u := r.take i
  let v := r.drop (i+1) ++ (second 0 w ++ List.replicate (room w.length-2*w.length) false)
  have e : payload w=u++(!w[i])::v := by
    have t := List.take_append_drop i r
    rw [List.drop_eq_getElem_cons a] at t
    have z : r[i]= !w[i] := by simp [r]
    rw [z] at t
    change r++_=_
    unfold u v
    rw [←List.cons_append,←List.append_assoc (r.take i),t]

  have z := h.ready
  rw [e] at z
  have s := z.packet 153 (by decide)
  rw [←e,width,show u.length=i by rw [show u=r.take i from rfl,List.length_take];omega,
    single] at s
  exact s

theorem visible {w : Bits} {d q : Nat} (p : prior w d)
    (a : Preview.Blank (run (code.row w) (age w.length d)) q) :
    edge w.length+age w.length d+70000*band w.length≤100000*(q+1) := by
  have r := budget w.length
  have e := margin w.length
  rcases times w.length d with l|l
  · have := (installed w).early l a
    omega
  have g : ¬Reaches (startAt w) := by
    intro u
    have := timely p u
    omega
  have i := (installed w).late g a
  have k := cost w
  omega

end Rule30.SparseTag.Shared

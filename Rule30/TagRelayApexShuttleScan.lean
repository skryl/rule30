import Rule30.TagRelayApexShuttleSchedule

/-! Literal commands read in reverse source order, followed by two
rounds of Shuttle. During the first traversal no visit can already
be an empty FIFO. -/
namespace Rule30.TagRelay.Apex.Pin.Shuttle.Load
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def period (v : Word) := v.length+18
def jobs (v : Word) : Schedule := fun n =>
  let j := n%period v
  if j<v.length then key v.length j (v[j]?.getD false)
  else table (slot (j-v.length))

def label (v : Word) := position (jobs v) waiting

theorem label_step (v : Word) (n : Nat) :
    label v (n+1)=act (jobs v n) (label v n) := step _ _ _

theorem repeating (v : Word) : Echo.Repeats (commands (jobs v)) (period v) := by
  intro n
  unfold commands jobs
  rw [Nat.add_comm (period v),Nat.add_mod_right]

theorem loader (v : Word) (j : Nat) (h : j<v.length) :
    jobs v j=key v.length j (v[j]?.getD false) := by
  rw [jobs,Nat.mod_eq_of_lt (show j<period v by unfold period;omega),if_pos h]

theorem before (v : Word) (n : Nat) (h : n≤v.length) : Clear (label v n) := by
  induction n with
  | zero => exact (by decide +kernel : Clear waiting)
  | succ n ih =>
    have k := ih (by omega)
    rw [label_step,loader _ _ h,use_key _ _ _ _ k.1]
    exact clear _ _ _ _ k

theorem read_prefix (v : Word) (x y : Word) (h : v=x++y) :
    label v x.length=read v.length 0 waiting x := by
  have claim (u : Word) (j : Nat) (a : j+u.length≤v.length)
      (same : ∀k,k<u.length → v[j+k]?=u[k]?) :
      label v (j+u.length)=read v.length j (label v j) u := by
    induction u generalizing j with
    | nil => rfl
    | cons b u ih =>
      rw [List.length_cons] at a
      have l := before v j (by omega)
      have p : v[j]?=some b := same 0 (by simp)
      have z : label v (j+1)=move v.length j b (label v j) := by
        rw [label_step,loader _ _ (by omega),p,use_key _ _ _ _ l.1]
        rfl
      rw [List.length_cons,show j+(u.length+1)=j+1+u.length by omega,read,←z]
      apply ih _ (by omega)
      intro k q
      rw [show j+1+k=j+(k+1) by omega,same _ (by simp [q])]
      rfl
  have t := claim x 0 (by rw [h,List.length_append];omega)
    (by intro k l;rw [Nat.zero_add,h,List.getElem?_append_left l])
  rw [Nat.zero_add] at t
  exact t

theorem loaded {l m r : Nat} (h : Fits l m r) :
    let v := records r m l
    used 0 (label v v.length)=true ∧ fifo 0 (label v v.length)=output m r := by
  dsimp only
  rw [read_prefix (records r m l) _ [] (List.append_nil _).symm,length,
    show r+m+l+2=l+m+r+2 by omega,collected]
  exact finish_correct _ _ h.2.1 h.2.2

end Rule30.TagRelay.Apex.Pin.Shuttle.Load

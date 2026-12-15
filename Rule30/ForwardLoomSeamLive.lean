import Rule30.ForwardLoomSeamScan

/-! Decode the exact live queue after every complete cycle. -/
namespace Rule30.ForwardLoom.Seam
open Watched Watched.Control

variable {u : Word} {q : Bool} {n : Nat}

theorem Prefix.offset (h : Prefix u q n) (v : Word) :
    first false (u++v)=(first q v).map (fun i => u.length+i) := by
  induction h generalizing v with
  | empty => simp
  | @snoc u q n b h e ih =>
    rw [List.append_assoc,List.singleton_append,ih,first,if_neg (by simp [e]),
      List.length_append,List.length_singleton]
    cases first (turn q b) v <;> simp <;> omega

theorem Prefix.negative (h : Prefix u true n) : first false u=none := by
  have a := h.offset []
  rw [List.append_nil] at a
  exact a

theorem admit {w : Word} (a : first false w=none) : Prefix w true (tally w) := by
  suffices z : ∀ (u v : Word) (q : Bool) (n : Nat),Prefix u q n →
      first q v=none → Prefix (u++v) true (tally (u++v)) by
    exact z [] w false 0 .empty a
  intro u v
  induction v generalizing u with
  | nil =>
    intro q n h e
    cases q
    · contradiction
    rw [List.append_nil,h.amount]
    exact h
  | cons b v ih =>
    intro q n h e
    rw [first] at e
    split at e
    · contradiction
    rename_i f
    have k : first (turn q b) v=none := by simpa using e
    rw [show u++b::v=(u++[b])++v by simp]
    exact ih _ _ _ (h.snoc (b:=b) (Bool.eq_false_iff.mpr f)) k

theorem Prefix.saveForever (h : Prefix u true n) {s m : Nat}
    (a : total u≤s) (l : s≤20*m) :
    savedWord (run (seed u) s) m=complete u := by
  rw [savedWord,(Seam.position _ _).endAt l,h.allLater a]

theorem Prefix.living (h : Prefix u true n) {k m : Nat} (l : total u+10*k≤20*m) :
    decode (run (seed u) (total u+10*k)) m=repeatAt n := by
  obtain ⟨z,_,v⟩ := state_at h.negative k
  have e : more (west (run (seed u) (total u+10*k)))=false := by
    rw [v.eq]
    have a : west (launch [] z)=tape [] := by
      funext i
      exact Watched.Control.left _ _ _
    rw [a,done]
  rw [decode,e,if_neg (by decide),h.saveForever (by omega) l,
    complete,tally_one,h.amount]
  rfl

theorem Prefix.returns (h : Prefix u true n) :
    Path (start u) (endAt u) (repeatAt n) := by
  have g := h.path []
  have t := h.position []
  rw [List.append_nil] at g t
  unfold whereAt at t
  rw [show endAt u=age u u n+2 by unfold endAt;omega]
  exact g.join (end_accept n)

theorem continued {w : Word} (a : first false w=none)
    {k m : Nat} (l : total w+10*k≤20*m) :
    let x := run (seed w) (total w+10*k)
    decode x m=after (start w) (endAt w+4*k) ∧
      decode x m=repeatAt (tally w) ∧
      issued (after (decode x m) 3)=returned (run x 10) ∧
      returned (run (flip x) 10)=lost := by
  have h := admit a
  have c := controls a k
  dsimp only
  rw [h.living l,combine,h.returns.same,(tail_command _ k).1]
  exact ⟨rfl,rfl,(repeats _).2.trans c.2.1.symm,c.2.2.1⟩

end Rule30.ForwardLoom.Seam

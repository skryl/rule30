import Rule30.QuickStopTripwirePulseResponse

/-! Seeing the four sites requires no clock. They cannot occur
in a permanently running Tripwire board. In a fresh comparison
copy they suffice at every eligible ordinary tick. -/
namespace Rule30.Quick.Stop.Free.Tripwire.Pulse

variable {x : Row} {i : Nat}

theorem available (a : Board x) (h : ∀r<i/22+3,stop x r=false) :
    ¬Packet (run x i) ∧
    ∀z, Receives (run x i) z → Response (patch x i z) (i/22) := by
  have e : 22*(i/22)+i%22=i := by omega
  have l := ready a h (t:=i%22) (by omega)
  rw [e] at l
  refine ⟨l.1,fun z s => ?_⟩
  have v := asynchronous a h (t:=i%22) (by omega) (z:=z) (by rw [e];exact s)
  rw [e] at v
  exact v

theorem warning (a : Board x) (h : Packet (run x i)) :
    ∃j, First (stop x) j ∧ loss x j≤i+98 ∧ (∀t,reports x t ↔ t=loss x j) := by
  have p : ∃k,k<i/22+3 ∧ stop x k=true := by
    apply Classical.byContradiction
    intro q
    exact (available a (i:=i) (fun k l => Bool.eq_false_iff.mpr
      (fun v => q ⟨k,l,v⟩))).1 h
  obtain ⟨k,l,u⟩ := p
  obtain ⟨j,e⟩ := earliest (show ∃r,stop x r=true from ⟨k,u⟩)
  have w : j≤k := by
    apply Nat.le_of_not_lt
    intro v
    exact Bool.false_ne_true ((e.2 _ v).symm.trans u)
  refine ⟨j,e,?_,(a.signal e).2.2.2⟩
  unfold loss empty countdown
  split <;> omega

def copy (i : Nat) := patch Window.witness i (put (run Window.witness i))

theorem consecutive (i : Nat) (l : i<7546) :
    ¬Packet (run Window.witness i) ∧ Response (copy i) (i/22) ∧
    ∃u, i+44≤u ∧ u≤i+98 ∧ u<7644 ∧ Clock (copy i) u := by
  have g := available (x:=Window.witness) (i:=i) (board Window.longCheck.1)
    (fun j v => Window.witnessStops.1.2 j (by omega))
  have s : Response (copy i) (i/22) := g.2 _ (puts _)
  obtain ⟨k,b,p,r⟩ := s.2.2.2
  have d := p.delays
  exact ⟨g.1,s,_,by omega,by omega,by omega,r⟩

end Rule30.Quick.Stop.Free.Tripwire.Pulse

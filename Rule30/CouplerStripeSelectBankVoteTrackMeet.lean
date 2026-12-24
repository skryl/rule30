import Rule30.CouplerStripeSelectBankVoteTrackFlag

/-! A record moves east with one orientation bit.
An incoming flag tests just the two cells of its current pair
at contact. A high second cell alone suffices if the old marker
lay on the eastern side of its pair. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Track
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

def contact (x : Row) (t : Nat) (i : Int) (a : Bool) :=
  let w := i-↑a.toNat
  Flag x t w ∧ (Both x t w ∨ (a=true ∧ Rule30.run x t (w+1)=true))

def post (k : Nat) (a : Bool) (t : Nat) := ↑t+Depth.spot k a

def Meets (x : Row) (k : Nat) (a : Bool) (t : Nat) := contact x t (post k a t) a

variable {x : Row} {s t k j : Nat} {a b : Bool}

theorem source (h : Meets x k a t) : ∃s,t=s+k ∧ Live x s k := by
  obtain ⟨s,u,r,w,g⟩ := fromFlag h.1
  unfold post Depth.spot at w
  have z : u=k := by omega
  subst u
  exact ⟨s,r,g⟩

theorem collision (x : Row) (s k : Nat) (a : Bool) :
    Meets x k a (s+k) ↔ Live x s k ∧
      (Depth.waiting (right x s) k=true ∨ (a=true ∧ Carrier.ray (right x s) k 1=true)) := by
  have e : post k a (s+k)-↑a.toNat=↑s-↑k := by unfold post Depth.spot;omega
  have f : Flag x (s+k) (↑s-↑k) ↔ Live x s k := by
    constructor
    · intro u
      obtain ⟨v,w,j,h,b⟩ := fromFlag u
      have g : v=s := by omega
      have l : w=k := by omega
      subst v
      subst w
      exact b
    exact toFlag
  unfold Meets contact
  dsimp only
  rw [e,pair,f,Depth.physical,show (↑s:Int)+1-↑k=↑s-↑k+1 by omega]

theorem begin (h : Pivot.Enabled x) (c : Clock x s) : Depth.waiting (right x s) 0=true := by
  obtain ⟨n,e⟩ := (Pivot.decides h.state s c.1).mp c.2.1
  obtain ⟨k,a,_,v⟩ := issue h c
  have p := v.scan.issue.entry.1
  have g := Pivot.atAsk h.state n
  rw [←e] at g
  have z := (g.fixed 0 (by decide)).trans (Flow.startEdge true).1
  simp only [Depth.waiting,Carrier.ray,Rule30.run,Int.natCast_zero,Int.sub_zero,z,p]
  rfl

theorem alive (h : Pivot.Enabled x) (c : Clock x s)
    (g : Depth.Scan (right x s) true j b) : Live x s k ↔ k≤j := by
  constructor
  · intro l
    by_cases u : k≤j
    · exact u
    have e := l.2 j (by omega)
    rw [g.stop] at e
    contradiction
  intro u
  refine ⟨c,?_⟩
  intro v l
  by_cases z : v=0
  · rw [z];exact begin h c
  exact g.early v (by omega) (by omega)

theorem passes (h : Pivot.Enabled x) (c : Clock x s) (l : 0<k)
    (g : Depth.Scan (right x s) true j b) :
    Meets x k a (s+k) ↔ Depth.spot j b<Depth.spot k a := by
  rw [collision,alive h c g]
  have u := Depth.nearSpot j b
  have z := Depth.nearSpot k a
  by_cases e : k<j
  · exact iff_of_true ⟨by omega,Or.inl (g.early k l e)⟩ (by omega)
  by_cases v : j<k
  · exact iff_of_false (fun r => by have := r.1;omega) (by omega)
  have p : k=j := by omega
  subst k
  rw [g.stop,g.side]
  cases a <;> cases b <;> simp [Depth.spot] <;> omega

end Rule30.WriteChain.Select.Bank.Vote.Track

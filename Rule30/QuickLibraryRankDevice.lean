import Rule30.QuickLibraryRankClock

/-!
One calendar and one set of recall coefficients work for every
choice of the lower half-line. In particular, changing the data
alone cannot retime a simultaneous read.
-/
namespace Rule30.Quick.Seven.Library.Rank
open Braid Seal Courier

structure Device (x : Row) (j r : Int) (n : Nat) (p : Plan) (s : Keys) : Prop where
  source : ∃ i l b, x=Courier.seed j i l b
  aligned : Seal.phase 0 j=64
  large : 1478≤n
  index : r=marker x j n
  endAt : r≤j-65
  flip : Flip x (periodAt n) r
  timing : ∀ a, p.loadAt<p.writeAt ∧ p.writeAt<p.addAt ∧
    p.addAt≤pairAt p s a ∧ pairAt p s a≤158
  space : 331<periodAt n
  soon : contact j r+160<2*periodAt n
  runs : ∀ y, Upper r y x → Loop y j r n p s

variable {x y : Row} {j r : Int} {i l b : Bool} {n t : Nat} {p : Plan} {s h : Keys}

private theorem common (v : Memory x j r i l b n t h) :
    ∃ s, ∀ y, Upper r y x → Loop y j r n (datesFor j r i l b) s := by
  let f := datesFor j r i l b
  let u := contact j r+f.loadAt
  have front : Flip (moving x u) (periodAt n) r := by
    rw [Flip,←moving_add,Nat.add_comm]
    exact v.station.front.later u
  obtain ⟨s,g⟩ := return_map front
  refine ⟨s,fun y e => ?_⟩
  have w : Memory y j r i l b n t h := ⟨v.toReceiver.copy e,v.far⟩
  obtain ⟨_,z⟩ := loop w
  refine ⟨z.writes,z.recalls,fun m => ?_,z.restore⟩
  have eq : Upper r (moving y (m*periodAt n+u)) (moving x u) := fun k hk =>
    (above e _ _ hk).trans (v.station.front.returns _ _ _ hk)
  have go (k : Nat) : input (row y j r n k) r f=Seal.read (moving y (k*periodAt n+u)) r := by
    unfold row input data atDate Rank.front Courier.visit u
    rw [←moving_add,←moving_add]
  change input _ _ f=Seal.map true s (input _ _ f)
  rw [go,go,show (m+1)*periodAt n+u=m*periodAt n+u+periodAt n by
    rw [Nat.succ_mul]; omega,moving_add y (m*periodAt n+u),g _ eq]

theorem device (a : Seal.phase 0 j=64) (i l b : Bool) (big : 1478≤n) :
    let x := Courier.seed j i l b
    let r := marker x j n
    ∃ s, Device x j r n (datesFor j r i l b) s := by
  intro x r
  obtain ⟨t,h,g⟩ := marked a i l b n big
  obtain ⟨s,w⟩ := common g
  have room := Seal.spacing g.station
  refine ⟨s,⟨i,l,b,rfl⟩,a,big,rfl,g.program.2.1,g.station.front,fun c => ?_,room,?_,w⟩
  · have t := dates (residue j r) (steering j r i l) (value j r i l b) (!c) s.2.2.1
      (polarity s (!c))
    dsimp only [datesFor,pairAt,recallAt] at t ⊢
    omega
  have lo : j-2*↑(periodAt n)≤r := (location (Courier.patch a i l b) n).1
  unfold contact hops
  omega

theorem prior (e : Upper (r-1) y x) : Upper r y x := fun _ h => e _ (by omega)

theorem Device.high (g : Device x j r n p s) (e : Upper (r-1) y x) (m : Nat) :
    Upper r (Courier.visit y n m) x := by
  intro k hk
  have h := g.flip.returns 0 m k hk
  rw [Nat.add_zero,moving_zero] at h
  exact (above e _ _ (by omega)).trans h

theorem Device.even (g : Device x j r n p s) (e : Upper (r-1) y x) (m : Nat) :
    Upper (r-1) (Courier.visit y n (2*m)) x := by
  intro k hk
  by_cases t : k=r
  · subst k
    unfold Courier.visit
    rw [above e _ r hk]
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show (2*(m+1))*periodAt n=periodAt n+(periodAt n+(2*m)*periodAt n) by
        rw [Nat.mul_succ,Nat.add_mul,Nat.two_mul (periodAt n)]; omega,g.flip.inverts,g.flip.inverts,ih]
      simp
  exact g.high e _ _ (by omega)

theorem Device.advance (g : Device x j r n p s) (e : Upper (r-1) y x) (m : Nat) :
    (input (row y j r n (2*m)) r p).1=false := by
  rw [(g.runs y (prior e)).issue (2*m) |>.1]
  obtain ⟨i,l,b,h⟩ := g.source
  have pr : Program (Courier.visit y n (2*m)) j r i l b :=
    ⟨g.aligned,g.endAt,by rw [←h]; exact g.high e _⟩
  rw [signal pr,←h,g.even e _ r (by omega)]
  simp

theorem Device.stop (g : Device x j r n p s) (e : Upper (r-1) y x) (m : Nat) :
    (input (row y j r n (2*m+1)) r p).1=true := by
  have k := (g.runs y (prior e)).branch (2*m)
  rw [k.1,k.2.1,g.advance e]; rfl

theorem Device.end_scan (g : Device x j r n p s) (e : Upper (r-1) y x) (m : Nat) :
    First (Courier.visit y n (2*m+1)) j r := by
  have z : Rightmost x (Courier.visit y n (2*m+1)) r := by
    refine ⟨?_,fun k hk => (g.high e _ k hk).symm⟩
    unfold Courier.visit
    rw [above e _ _ (by omega)]
    exact (odd g.flip m).1
  obtain ⟨i,l,b,h⟩ := g.source
  rw [h] at z
  exact detect g.aligned g.endAt z

end Rule30.Quick.Seven.Library.Rank

import Rule30.DoubleRelayReturnDrain

/-!
A shorter live X head moves the displaced amount into Y. The
altered transfer now ends earlier and the longer final loop gives
the same absolute report date. The changed routes are distinguished
by full observations, even for arbitrarily large transfers.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Return
open Ruler Packet
open Drift (charge span center)

variable {x : Row} {k m r q c s : Nat}

theorem Ride.gate (h : Ride x (r+1) q c) (p : Drift.turn q=true) (e : Bool) :
    let z := Contact.revise (center x q) e
    frame z 2 20=e ∧ raw (Contact.write z)=(charge q+(!e).toNat)%4 := by
  obtain ⟨u,g,d⟩ := h
  have f : ∀ j≥ -2, center x q j=center u q j :=
    fun _ _ => d.2 _ (by unfold lag;omega)
  have v : ∀ j≥ -2,
      Contact.revise (center x q) e j=Contact.revise (center u q) e j := by
    intro j hj
    cases e
    · exact f _ hj
    simp only [Contact.revise,if_true,Recurrent.toggle,f _ hj]
  dsimp only
  rw [Ruler.same v _ _ (by omega),raw,Contact.write,low,high,Ruler.same v _ _ (by omega),
    Ruler.same v _ _ (by omega)]
  exact g.gate p e

theorem Ride.redirect (h : Ride x (r+1) q c) (p : Drift.turn q=true) (ne : q≠0) :
    let z := Recurrent.toggle x (Drift.site 0 q)
    sim.Rel (Return.bump r q c) (run x 2) ∧
    sim.Rel (test 0 q (c+(r+1))) z ∧
    sim.Rel (drain (charge q+c+(r+1))) (run z 16) ∧
    run x 2 (Drift.site 0 q+2)=false ∧ run z 2 (Drift.site 0 q+2)=true ∧
    raw (Contact.write (center x q))=(charge q+1)%4 ∧
    raw (Contact.write (center z q))=charge q%4 ∧
    (∀ j, z j≠x j ↔ j=Drift.site 0 q) := by
  have a := h.gate p false
  have b := h.gate p true
  rw [←Drift.revise] at b
  dsimp only at b
  change frame (center x q) 2 20=false ∧ raw (Contact.write (center x q))=(charge q+1)%4 at a
  rw [Drift.along,show (20:Int)+↑(2:Nat)+↑(span q)=Drift.site 0 q+2
        by unfold Drift.site Split.line;omega] at a b
  have u := (h.shorten (s:=0) (by omega)).release
  have w := Accepted.drain u
  rw [show charge (q+2*(c+(r+1-0)))=charge q+c+(r+1) by unfold charge;omega] at w
  exact ⟨Accepted.bump h p,Accepted.moving (h.shorten (by omega)) ne,w,a.1,b.1,a.2,b.2,Recurrent.toggle_one _ _⟩

theorem Ride.redistribute (h : Ride x r q c) (lt : s<r) (pos : q≠0)
    (k : Nat) (b : lag r q c≤m) :
    let z := Recurrent.toggle x (Drift.site s q)
    let a := c+(r-s)
    sim.Rel (test r q c) x ∧ inspect x k m=test r q c ∧
    sim.Rel (test s q a) z ∧ inspect z k m=test s q a ∧
    First x (lag r q c+9) ∧ First z (lag r q c+9) ∧
    ∀ i≤charge (q+s+2*a),
      let w := run z (span s+16+wait (q+s+2*a) i)
      sim.Rel (drain (charge (q+s+2*a)-i)) w ∧
      inspect w k m=drain (charge (q+s+2*a)-i) := by
  have g := h.shorten lt
  have e : lag s q (c+(r-s))=lag r q c := by unfold lag;omega
  have v : lag s q (c+(r-s))≤m := e.symm ▸ b
  have w := g.report
  rw [e] at w
  obtain ⟨i,j⟩ := h.live k pos b
  obtain ⟨u,l⟩ := g.live k pos v
  refine ⟨i,j,u,l,h.report,w,?_⟩
  intro n hn
  dsimp only
  rw [run_add]
  exact (g.consume k v).1 n hn

theorem change (k y q n s m : Nat) (ok : y+q+s+2*n≤k) (pos : q≠0) (nz : 0<n)
    (b : 64+512*(y+q+s+2*n)≤m) :
    let z := run (seed k (y+q+s+2*n) y) (512*y+span q)
    let w := Recurrent.toggle z (Drift.site s q)
    let value := charge (q+s+2*n)
    inspect z k m=test (s+2*n) q 0 ∧ inspect w k m=test s q (2*n) ∧
    inspect (run z (span (s+2*n)+16)) k m=drain value ∧
    inspect (run w (span s+16)) k m=drain (value+n) ∧
    First z (lag (s+2*n) q 0+9) ∧ First w (lag (s+2*n) q 0+9) := by
  have h := live k (y+q+s+2*n) y q ok (by omega)
  rw [show y+q+s+2*n-y-q=s+2*n by omega] at h
  have v := (h.consume k (by unfold lag;omega : lag (s+2*n) q 0≤m)).1 0 (by omega)
  obtain ⟨_,d,_,e,a,f,g⟩ := h.redistribute (s:=s) (by omega) pos k
    (by unfold lag;omega : lag (s+2*n) q 0≤m)
  have u := g 0 (by omega)
  rw [show 0+(s+2*n-s)=2*n by omega] at e u
  rw [show q+(s+2*n)+2*0=q+s+2*n by omega] at v
  simp only [wait,Nat.mul_zero,Nat.zero_min,span,Nat.mul_zero,Nat.add_zero,Nat.sub_zero,run] at v u
  rw [show charge (q+s+2*(2*n))=charge (q+s+2*n)+n by unfold charge;omega] at u
  exact ⟨d,e,v.2,u.2,a,f⟩

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Return

import Rule30.CouplerStripeIgnitionFirst

/-! The same interior computation occurs within the finite
two-stripe valve enclosure throughout a long initial flight. The
carrier beyond the enclosure is no longer infinite. -/
namespace Rule30.WriteChain.Ignition
open Strip
open Halo (Near Mark)
open Valve (Mode target guard device)
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem fuel (n a : Nat) : n≤Forge.charge n a := by
  have b := Counter.increasing (show 0<1 by decide)
  have c := Counter.increasing (show 1<n+2 by omega)
  have s : 1≤Counter.tap (n+2)-1 := by omega
  have d := Nat.mul_le_mul_right (2^(n+2)) s
  rw [Nat.one_mul] at d
  have z := Nat.lt_two_pow_self (n:=n+2)
  have p := (Forge.charged n a).2.2.2
  have m := Abacus.bounds n
  have e : n≤Counter.start (Abacus.width n) := by
    rw [Abacus.width,Counter.start,Counter.ready,show n+3-1=n+2 by omega]
    omega
  unfold Forge.seedAge at p
  omega

variable {v : Mode} {d q : Bool} {n a t : Nat}

theorem same (v : Mode) (d q : Bool) (h : t+10≤Forge.charge n a) :
    Near (run (device n a v d q) (4+t)) (run (field v d q) (4+t)) (25+↑t) := by
  intro j l
  apply (near n a v d q).after
  rw [Forge.center,show Forge.fixed 1=16 by decide,(Forge.position n a 1).1,
      show Abacus.origin 1=6 by decide]
  omega

theorem command (v : Mode) (d q : Bool) (h : t+10≤Forge.charge n a) (i : Nat) :
    Mark (run (device n a v d q) (4+t)) i true false ↔
    i=edge v d q t ∧ Pair (data v d q t) true false := by
  have := boundsAt v d q t
  exact (picture v d q t).command (same v d q h) (by omega)

theorem permitted {i : Nat} (h : t+10≤Forge.charge n a)
    (p : Mark (run (device n a v d q) (4+t)) i true false) : (d || q)=true := by
  cases d <;> cases q <;> try rfl
  have z := ((command _ _ _ h _).mp p).2
  rcases quiet v t with e|e <;> rw [e] at z <;> exact False.elim (Bool.false_ne_true z.2.1)

theorem received (h : t+12≤Forge.charge n a) (p : Pair (data v d q t) true false) :
    let i := edge v d q t
    let x := device n a v d q
    Response x (4+t) i ∧ pick (run x (4+(t+2))) i=route (data v d q t) := by
  refine ⟨response ((command _ _ _ (by omega : t+10≤Forge.charge n a) _).mpr ⟨rfl,p⟩),?_⟩
  have e := same v d q (n:=n) (a:=a) (t:=t+2) (by omega)
  have g := (act p).2.2.2.1
  have b := boundsAt v d q t
  rw [pick,e _ (by omega),e _ (by omega)]
  exact g

def Witness (v : Mode) (d q : Bool) (k t : Nat) :=
  k+11≤t ∧ k≤edge v d q t ∧ 2*edge v d q t+k<t ∧
  k<(data v d q t).length ∧ Pair (data v d q t) true false

theorem witness (v : Mode) (d q : Bool) (k : Nat) :
    ∃t,(d || q)=true → Witness v d q k t := by
  by_cases h : (d || q)=true
  · obtain ⟨t,l,r,u,c,p,_⟩ := recurring (v:=v) h k
    exact ⟨t,fun _ => ⟨by omega,r,u,c,p⟩⟩
  exact ⟨0,fun g => False.elim (h g)⟩

theorem common (v : Mode) (k : Nat) :
    ∃m,∀d q : Bool,(d || q)=true → ∃t,t+12≤m ∧ Witness v d q k t := by
  obtain ⟨a,f⟩ := witness v false true k
  obtain ⟨b,g⟩ := witness v true false k
  obtain ⟨c,r⟩ := witness v true true k
  refine ⟨a+b+c+12,fun d q h => ?_⟩
  cases d <;> cases q
  · contradiction
  · exact ⟨a,by omega,f h⟩
  · exact ⟨b,by omega,g h⟩
  exact ⟨c,by omega,r h⟩

end Rule30.WriteChain.Ignition

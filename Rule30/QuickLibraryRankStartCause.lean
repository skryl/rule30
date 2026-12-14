import Rule30.QuickLibraryRankStartProbe

/-!
Three independent one-cell comparisons on an open round. Reversing
the first write reverses the second too. Reversing just the second
leaves the controller with unequal inputs. Reversing only the carry
leaves both inputs unchanged. The latter two comparisons suppress
all later deep comparisons.
-/
namespace Rule30.Quick.Seven.Library.Rank.Start
open Braid Seal Packet

def clock (first : Bool) := if first then 142 else 718

def site (first : Bool) : Int := if first then 3 else 2

def trial (x : Row) (first : Bool) := changeAt x (site first) (clock first)

def raw (first : Bool) (t : Nat) :=
  let z := Packet.evolve (window true true) (clock first)
  let e := z ^^^ (if first then 4 else 2)
  Packet.evolve e (t-clock first)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem table (f : Bool) :
    (raw f 758).testBit 2=f ∧ (raw f 758).testBit 1=true ∧ (raw f 758).testBit 0=true ∧
    (raw f 759).testBit 0=false ∧ (raw f 760).testBit 0=(!f) ∧
    (raw f 1152).testBit 2=f ∧ (raw f 1152).testBit 1=true ∧ (raw f 1152).testBit 0=true := by
  decide +revert +kernel

variable {x : Row}

private theorem check (g : Ready x true true) (f : Bool) (t : Nat) (a : 758≤t) (b : t≤1152)
    (i : Nat) (lo : i<3) : (raw f t).testBit i=trial x f t (1+↑i) := by
  have bound : clock f≤718 := by cases f <;> decide
  let z := Packet.evolve (window true true) (clock f)
  have data : Has (moving x (clock f)) 1 (2318-2*clock f) z := by
    intro j hj
    rw [moving,show (1:Int)+↑j+↑(clock f)=1+↑(clock f)+↑j by omega]
    exact g.filled.after _ (by omega) j hj
  have e : Has (Seal.edit (moving x (clock f)) (site f)) 1 (2318-2*clock f)
      (z ^^^ (if f then 4 else 2)) := by
    intro j hj
    have bit : (if f then 4 else (2:Nat)).testBit j=decide ((1:Int)+↑j=site f) := by
      cases f
      · change (2^1:Nat).testBit j=_
        rw [Nat.testBit_two_pow]; simp [site]; omega
      change (2^2:Nat).testBit j=_
      rw [Nat.testBit_two_pow]; simp [site]; omega
    rw [Nat.testBit_xor,data j hj,bit,Seal.edit]
    split <;> simp_all
  rw [trial,changeAt,if_neg (by omega),moving,
    show (1:Int)+↑i+↑(t-clock f:Nat)=1+↑(t-clock f:Nat)+↑i by omega]
  exact e.after _ (by omega) i lo

theorem writes (g : Ready x true true) (f : Bool) :
    let y := trial x f
    moving x (clock f) (site f)=false ∧
    Pair (y 758) 4 false f true ∧ y 758 1=true ∧ y 759 1=false ∧ y 760 1=(!f) ∧
    Ready (y 1152) f true := by
  intro y
  have h := table f
  rw [check g _ _ (by decide) (by decide) _ (by decide),
    check g _ _ (by decide) (by decide) _ (by decide),
    check g _ _ (by decide) (by decide) _ (by decide),
    check g _ _ (by decide) (by decide) _ (by decide),
    check g _ _ (by decide) (by decide) _ (by decide),
    check g _ _ (by decide) (by decide) _ (by decide),
    check g _ _ (by decide) (by decide) _ (by decide),
    check g _ _ (by decide) (by decide) _ (by decide)] at h
  change y 758 3=f ∧ y 758 2=true ∧ y 758 1=true ∧ y 759 1=false ∧ y 760 1=(!f) ∧
    y 1152 3=f ∧ y 1152 2=true ∧ y 1152 1=true at h
  obtain ⟨c,d,a,b,e,u,v,w⟩ := h
  have high (t : Nat) : Upper 3 (y t) (moving x t) := by
    intro i hi
    exact higher _ _ _ _ i (by unfold site; split <;> omega)
  refine ⟨?_,⟨c,d,?_⟩,a,b,e,?_⟩
  · cases f
    · exact g.results.2
    exact g.results.1
  · have j := g.pair.1.active
    rw [high _ 4 (by decide),high _ (4+1) (by decide)]
    exact j
  intro i hi
  by_cases k : i>3
  · rw [high _ _ k,g.again.high _ k,initial,if_pos k]
  rcases show i=1 ∨ i=2 ∨ i=3 by omega with z|z|z <;> subst i <;> simp [initial,u,v,w]

theorem first_write (g : Ready x true true) :
    Rightmost base (trial x true 1152) 3 ∧ Probe (trial x true 1152) 3 := by
  have z := (writes g true).2.2.2.2.2
  have h : Rightmost base (trial x true 1152) 3 :=
    ⟨by rw [original.input.1,z.input.1]; decide,fun i hi => (z.high _ hi).symm⟩
  exact ⟨h,probe h (by decide)⟩

theorem second_write (g : Ready x true true) :
    let y := trial x false 1152
    Probe y 2 ∧ ∀ m, admissionBit y m=false ∧ (Probe (cycle y (m+1)) 3 ∨ Probe (cycle y (m+1)) 2) := by
  intro y
  have z : Ready y false true := (writes g false).2.2.2.2.2
  have h : Upper (3-1) y base := lower z.high (z.input.1.trans original.input.1.symm)
  have w : Rightmost base y 2 :=
    ⟨by rw [original.input.2.1,z.input.2.1]; decide,fun i hi => (h _ hi).symm⟩
  exact ⟨probe w (by decide),fun m => ⟨z.silent (by decide) m,z.closed (by decide) m⟩⟩

theorem carry (g : Ready x true true) (m : Nat) :
    Probe (cycle (reverse x 0) m) (if m%2=0 then 1 else 3) := by
  have e := (g.cut 0 (by rw [(g.outputs 0).1]; rfl)).1
  have base' : Ready (moving x 1152) false false := g.again
  have h : Rightmost (moving x 1152) (reverse x 0) 1 := by
    have a : Upper 0 (moving x 1152) base := fun i hi =>
      (base' i hi).trans (original i hi).symm
    exact ⟨by rw [a _ (by decide)];exact e.1,fun i hi => (a _ (by omega)).trans (e.2 i hi)⟩
  have first := base'.live m
  have later : Rightmost (cycle (moving x 1152) m) (cycle (reverse x 0) m) 1 :=
    ⟨(h.after _).1,Seal.above h.2 _⟩
  unfold status at first
  split
  next even =>
    rw [if_pos even] at first
    have a : Upper 0 (cycle (moving x 1152) m) base := fun i hi =>
      (first i hi).trans (original i hi).symm
    exact probe ⟨by rw [←a _ (by decide)];exact later.1,
      fun i hi => (a _ (by omega)).symm.trans (later.2 i hi)⟩ (by decide)
  next odd =>
    rw [if_neg odd] at first
    apply probe _ (by decide)
    exact ⟨by rw [←later.2 3 (by decide),original.input.1,first.input.1]; decide,
      fun i hi => (first.high _ hi).symm.trans (later.2 i (by omega))⟩

end Rule30.Quick.Seven.Library.Rank.Start

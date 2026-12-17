import Rule30.PentaTollSwiftWakePulseFour

/-!
Every consecutive triple of doubled columns implements a
recurring controlled-controlled toggle with fixed polarities.
The two complemented copies and the updated target are
simultaneous raw cells. The eight input combinations and any
finite suffix above them occur in one unmodified trajectory.
The proof selects a phase, without routing one gate into the next.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Pulse
open Carrier ZeroReturn Ring
set_option Elab.async false
set_option maxHeartbeats 2100000

variable {x : Row} {c : State} (b : Bank x c) {i t : Nat}

theorem separated {k : Nat} (p : i<k) : (b.cell i).site+2<(b.cell k).site := by
  let s := ready b i+ready b k
  have r := (b.ordered p).2.1
  have h (t : Nat) (l : s≤t) := rail b (i:=i) (t:=t) (by unfold s at *;omega)
  have u : (b.cell k).tick≤s := by unfold s ready;omega
  obtain ⟨t,a,_,_,d⟩ := both b u false
  have e : (b.cell i).site+1≠(b.cell k).site := by
    intro bad
    have z := h t a
    rw [bad] at z
    exact Bool.false_ne_true (d.symm.trans z)
  have f : (b.cell i).site+1≠(b.cell k).site-1 := by
    intro bad
    have z := h s (by omega)
    rw [bad] at z
    exact Bool.false_ne_true (((b.exact k).1.1 _ u).symm.trans z)
  omega

def Gate (i t : Nat) (u v w : Bool) (f : Nat → Bool) :=
  let a := f 0
  let d := f 1
  let z := f 2
  let j := (b.cell (i+2)).site
  ray x t (j-2)=evaluate u v w a d ∧
  ray x t (j-1)=false ∧ ray x t j=z ∧
  ray x (t+1) ((b.cell i).site+2)=(!a) ∧
  ray x (t+1) ((b.cell (i+1)).site+2)=(!d) ∧
  ray x (t+1) j=(((a ^^ u) && (d ^^ v)) ^^ (z ^^ w))

def Sensitive (i t : Nat) (f : Nat → Bool) :=
  let j := (b.cell (i+2)).site
  let y := drop (ray x t) j
  y (b.cell i).site=f 0 ∧ y (b.cell (i+1)).site=f 1 ∧ y j=f 2 ∧
  ray y 1 j=f 2 ∧ ∀ d,2≤d → ray y d j=(b.read (i+2) (t+d) ^^ f 2)

def Series (i t : Nat) (u v w : Bool) :=
  ready b (i+2)≤t ∧ Pattern b i t u v w

variable {u v w : Bool}

theorem recurring (i lo : Nat) :
    ∃ t u v w, lo≤t ∧ t<max lo (ready b (i+2))+gap i ∧ Series b i t u v w := by
  obtain ⟨t,a,h,z⟩ := odd b (i:=i) (t:=max lo (ready b (i+2))) (by unfold ready;omega)
  have r : (b.cell (i+2)).tick≤t := by unfold ready at *;omega
  obtain ⟨u,v,w,p⟩ := pattern b r z
  exact ⟨t,u,v,w,by omega,h,by omega,p⟩

theorem operation (l : ready b (i+2)≤t)
    (a : b.drive (i+2) t=evaluate u v w (b.read i t) (b.read (i+1) t))
    {f : Nat → Bool} (inputs : ∀ k,k<3 → b.read (i+k) t=f k) :
    Gate b i t u v w f := by
  have p : ready b i≤t := Nat.le_trans (clockOrder b (by omega)) l
  have q : ready b (i+1)≤t := Nat.le_trans (clockOrder b (by omega)) l
  have r : (b.cell (i+2)).tick≤t := by unfold ready at l;omega
  have g : b.read i t=f 0 := inputs 0 (by decide)
  have h := inputs 1 (by decide)
  have z := inputs 2 (by decide)
  rw [g,h] at a
  refine ⟨a,(b.exact _).1.1 _ r,z,(copy b p).trans (congrArg Bool.not g),
    (copy b q).trans (congrArg Bool.not h),?_⟩
  change b.read (i+2) (t+1)=_
  rw [b.update _ _ r,a,z,evaluate]
  simp only [Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

theorem sensitivity (l : (b.cell (i+2)).tick≤t) (a : b.drive (i+2) t=true)
    {f : Nat → Bool} (inputs : ∀ k,k<3 → b.read (i+k) t=f k) :
    Sensitive b i t f := by
  have h := pulse b l a
  have p := separated b (show i<i+2 by omega)
  have q := separated b (show i+1<i+2 by omega)
  have z : ray x t (b.cell (i+2)).site=f 2 := inputs 2 (by decide)
  refine ⟨?_,?_,?_,h.reload.2.1.trans z,?_⟩
  · rw [drop,invert,if_neg (by omega)];exact inputs 0 (by decide)
  · rw [drop,invert,if_neg (by omega)];exact inputs 1 (by decide)
  · rw [drop,invert,if_neg (by omega)];exact z
  intro d r
  rw [(h.memory r).1,←Carrier.add,z]
  rfl

theorem truthTable (p : Series b i t u v w) (n lo : Nat) (f : Nat → Bool) :
    ∃ m,let s := t+gap i*m
        lo≤s ∧ (∀ k,k<n+3 → b.read (i+k) s=f k) ∧
        Gate b i s u v w f ∧ (evaluate u v w (f 0) (f 1)=true → Sensitive b i s f) := by
  obtain ⟨m,h,z⟩ := b.suffix i t (n+3) lo f
  let s := t+gap i*m
  have l : ready b (i+2)≤s := Nat.le_trans p.1 (Nat.le_add_right _ _)
  have q (k : Nat) (v : k<3) : b.read (i+k) s=f k := z _ (by omega)
  have e : b.drive (i+2) s=evaluate u v w (b.read i s) (b.read (i+1) s) := p.2 m
  refine ⟨m,h,z,operation b l e q,fun g => sensitivity b (by unfold ready at l;omega) ?_ q⟩
  rw [e,show b.read i s=f 0 from q 0 (by decide),q 1 (by decide),g]

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Pulse

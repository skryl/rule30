import Rule30.ForwardLoomShutter

/-!
A stationary guard on the two moving fronts. A sufficiently early
eastern bit reports. If the western bit wins, a moving shield excludes
the word forever, regardless of the eastern bit and everything after it.
-/
namespace Rule30.ForwardLoom.Shutter
open Quick.Seven.Library.Steer (Present base wall)

def detector : Detector where
  start := -64
  pattern := List.ofFn (fun i : Fin 65 => decide (i.val=64))
  nonempty := by intro h;have h' := congrArg List.length h;rw [List.length_ofFn] at h';contradiction

theorem literal (x : Row) :
    detector.fires x ↔ x 0=true ∧ ∀ i : Int, -64≤i → i<0 → x i=false := by
  have pin (i : Nat) (hi : i<detector.pattern.length) :
      detector.pattern.get ⟨i,hi⟩=decide (i=64) := by
    simp only [detector,List.get_eq_getElem,List.getElem_ofFn]
  have len : detector.pattern.length=65 := by simp only [detector,List.length_ofFn]
  have origin : detector.start= -64 := rfl
  constructor
  · intro h
    constructor
    · have e := h ⟨64,by omega⟩
      rw [pin] at e
      exact e
    intro i lo hi
    have e := h ⟨(i+64).toNat,by omega⟩
    rw [pin,decide_eq_false (by omega),origin] at e
    dsimp only at e
    rwa [show -64+↑(i+64).toNat=i by omega] at e
  rintro ⟨a,b⟩ ⟨i,hi⟩
  rw [pin,origin]
  dsimp only
  by_cases e : i=64
  · subst i
    exact a
  rw [decide_eq_false e]
  exact b _ (by omega) (by omega)

private theorem dense : ∀ d : Fin 137, ¬ ∀ i : Fin 7, base (↑d.val+↑i.val)=false := by
  decide +kernel

variable {x : Row} {u v n m : Nat}

theorem sealed (h : Present x (-31) true) (t : Nat) : ¬detector.fires (run x t) := by
  intro f
  let k := t/11
  have g : Present (run x (11*k)) (-31+↑k) true := by
    simpa [Quick.Seven.Library.Steer.dur,Quick.Seven.Library.Steer.move] using h.repeat k
  let z : Int := -31+↑k+25*↑(t%11:Nat)
  let d : Fin 137 := ⟨((-64-z)%137).toNat,by omega⟩
  apply dense d
  intro i
  have a := ((literal _).mp f).2 (-64+↑i.val) (by omega) (by omega)
  have b := g.shield (t%11) (-64+↑i.val) (by omega)
  rw [←run_add,show 11*k+t%11=t by dsimp [k];omega,a,wall] at b
  change false=base (-64+↑i.val-z) at b
  have e : base (-64+↑i.val-z)=base (↑d.val+↑i.val) := by
    unfold base
    dsimp [d]
    congr 2
    omega
  rw [e] at b
  exact b.symm

def First (x : Row) (t : Nat) :=
  detector.fires (run x t) ∧ ∀ s<t, ¬detector.fires (run x s)

theorem Waiting.before (h : Waiting x u v) (s : Nat) (a : s<u) (b : s<v) :
    ¬detector.fires (run x s) := by
  have q := h.advance s (by omega) (by omega) (by omega)
  have bit := (q.fronts (by omega)).2.1 0 (by omega) (by omega)
  intro e
  rw [((literal _).mp e).1] at bit
  contradiction

theorem Waiting.early (h : Waiting x u v) (a : v+64<u) : First x v := by
  have q := h.advance v (by omega) (by omega) (by omega)
  rw [Nat.sub_self] at q
  refine ⟨(literal _).mpr ⟨q.bit,?_⟩,fun s hs => h.before _ (by omega) hs⟩
  intro i hi lo
  exact (q.fronts (by omega)).2.1 i (by omega) (by omega)

theorem Waiting.late (h : Waiting x u v) (a : u<v) (s : Nat) :
    ¬detector.fires (run x s) := by
  by_cases lo : s<u
  · exact h.before _ lo (by omega)
  have q := h.advance u (by omega) (by omega) (by omega)
  rw [Nat.sub_self] at q
  rw [show s=u+(s-u) by omega,run_add]
  exact sealed (q.close (by omega)) _

def closeAt (m : Nat) := 137*(m+1)
def arrive (n : Nat) := 137*(n+1)+64
def Counters (x : Row) (n m : Nat) := Waiting x (closeAt m) (arrive n)

theorem Counters.sub (h : Counters x n m) (k : Nat) (a : k≤n) (b : k≤m) :
    Counters (run x (137*k)) (n-k) (m-k) ∧
    ∀ s<137*k, ¬detector.fires (run x s) := by
  unfold Counters closeAt arrive at *
  constructor
  · have q := h.advance (137*k) (by omega) (by omega) (by omega)
    rw [show 137*(m+1)-137*k=137*(m-k+1) by omega,
      show 137*(n+1)+64-137*k=137*(n-k+1)+64 by omega] at q
    exact q
  intro s hs
  exact h.before _ (by omega) (by omega)

theorem Counters.first (h : Counters x n m) (a : n<m) : First x (arrive n) := by
  apply Waiting.early h
  dsimp [closeAt,arrive]
  omega

theorem Counters.never (h : Counters x n m) (a : m≤n) (s : Nat) :
    ¬detector.fires (run x s) := by
  apply Waiting.late h _ s
  dsimp [closeAt,arrive]
  omega

theorem Counters.exact (h : Counters x n m) : detector.eventually x ↔ n<m := by
  constructor
  · rintro ⟨s,f⟩
    exact Nat.gt_of_not_le (fun a => h.never a s f)
  exact fun a => ⟨_,(h.first a).1⟩

end Rule30.ForwardLoom.Shutter

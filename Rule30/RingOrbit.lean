import Rule30.RingTime

/-!
The least period and a phase choice are both visible in finite pieces
of a single ordinary Rule 30 row. Changing one zero at a marked input
selects the opposite phase at every later old zero in the window.
-/
namespace Rule30.RingScan

def lone : Setup := ⟨spike,0,single,rfl⟩

def Seen (x : Tape) (b p : Nat) :=
  0<p ∧ (∀ i<p,x (b+i+p)=x (b+i)) ∧
  ∀ q,0<q → q<p → ∃ i<p,x (b+i+q)≠x (b+i)

theorem detected {x : Tape} {b p : Nat} (h : Repeats x b p) (a : Least x p) :
    Seen x b p := by
  refine ⟨a.1,fun i _ => h _ (by omega),?_⟩
  intro q hq lt
  apply Classical.byContradiction
  intro bad
  let y : Tape := fun i => x (i+q)
  have g : Repeats y b p := by
    intro i hi
    unfold y
    rw [show i+p+q=i+q+p by omega,h _ (by omega)]
  have eq : Equal y x := g.same h a.1 (fun i hi =>
    Classical.byContradiction (fun e => bad ⟨i,hi,e⟩))
  exact Nat.not_le_of_gt lt (a.2.2 q hq eq)

namespace Setup
variable (g : Setup) {n i : Nat}

theorem ample (n : Nat) :
    g.src.edge (n+1)+2+4*g.src.size n+2*g.src.size n*n+2*g.src.size n+2<g.width n := by
  have z := g.room n
  rw [Nat.mul_add] at z
  have m := (ring g.src n).small
  have q := Nat.mul_le_mul_right n m
  have u := sufficient g.src n
  rw [edge_step,Nat.mul_assoc]
  omega

theorem observed (n : Nat) :
    Seen (g.view n) (g.src.edge n) (g.src.size n) := by
  have a := ring g.src n
  have z := detected a.stable a.least
  have b := g.ample n
  have c := far (s:=g.src) n
  refine ⟨z.1,?_,?_⟩
  · intro i hi
    rw [g.sampled _ _ (by omega),g.sampled _ _ (by omega)]
    exact z.2.1 i hi
  intro q hq lt
  obtain ⟨i,hi,f⟩ := z.2.2 q hq lt
  exact ⟨i,hi,by rw [g.sampled _ _ (by omega),g.sampled _ _ (by omega)]; exact f⟩

theorem branch (d : g.src.Doubles n) :
    ∃ i,g.src.edge (n+1)≤i ∧ i<g.src.edge (n+1)+2*g.src.size n ∧
    g.src.Anchor n i ∧
    ∀ k≥i,k+g.src.size n<g.width n → ∀ v : Bool,
    atTime (replace (g.view n) i v) (g.tick (n+1)-g.tick n) k=
      g.view (n+1) (k+if v then g.src.size n else 0) := by
  have f := far (s:=g.src) n
  have l := g.larger n
  obtain ⟨i,a,b,c⟩ := anchor d _ f
  refine ⟨i,a,b,c,?_⟩
  intro k hk u v
  rw [g.test n i k (by omega),launch d (by omega) c v k hk,
    g.sampled (n+1) _ (by split <;> omega)]

theorem routes (d : g.src.Doubles n) :
    ∃ i, g.src.edge (n+1)≤i ∧ ∀ r≤n,
    let k := i+2*g.src.size n*r
    k+g.src.size n<g.width n ∧
    g.view n k=false ∧ g.view n (k+g.src.size n)=false ∧
    g.view (n+1) k=false ∧ g.view (n+1) (k+g.src.size n)=true ∧
    ∀ v : Bool,atTime (replace (g.view n) i v) (g.tick (n+1)-g.tick n) k=v := by
  obtain ⟨i,a,b,c,h⟩ := g.branch d
  refine ⟨i,a,?_⟩
  intro r hr
  let k := i+2*g.src.size n*r
  have f := far (s:=g.src) n
  have m := Nat.mul_le_mul_left (2*g.src.size n) hr
  have w := g.ample n
  have l := g.larger n
  have e : i≤k := Nat.le_add_right _ _
  have j : k+g.src.size n<g.width n := by unfold k;omega
  have r₀ := (ring g.src n).stable
  have z : g.src.tape n k=false := by
    unfold k
    rw [Nat.mul_comm 2, Nat.mul_assoc, r₀.multiple (2*r) i (by omega),c.old]
  have y : g.src.tape (n+1) k=false :=
    ((coincides d).multiple r i a).trans c.new
  have u : g.src.tape (n+1) (k+g.src.size n)=true :=
    (contrast d (by omega) z).trans (by rw [y];rfl)
  have y₀ : g.view (n+1) k=false := (g.sampled _ _ (by omega)).trans y
  have y₁ : g.view (n+1) (k+g.src.size n)=true := (g.sampled _ _ (by omega)).trans u
  refine ⟨j,(g.sampled _ _ (by omega)).trans z,(g.sampled _ _ (by omega)).trans
    ((r₀ _ (by omega)).trans z),y₀,y₁,?_⟩
  intro v
  rw [h k e j v]
  cases v
  · exact y₀
  exact y₁

theorem stages (k : Nat) :
    Seen (g.view (g.src.stage k)) (g.src.edge (g.src.stage k)) (3*2^k) ∧
    Seen (g.view (g.src.stage k+1)) (g.src.edge (g.src.stage k+1)) (3*2^(k+1)) := by
  obtain ⟨a,b⟩ := rank g.src k
  rw [Nat.pow_succ,← Nat.mul_assoc,← a,Nat.mul_comm (g.src.size _),← b]
  exact ⟨g.observed _,g.observed _⟩

end Setup
end Rule30.RingScan

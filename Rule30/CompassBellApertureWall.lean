import Rule30.Cascade

/-!
A stationary gate may open once every T ticks. Its intended column
is high except at time one in the cycle. The half-line to its left
is obtained by solving the local rule for the western input. Every
column has period T and the spatial tail is eventually periodic.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture

abbrev Duo := Bool × Bool

def lamp (T t : Nat) : Bool := decide (t%T≠1)

/-- Pair of adjacent columns at sites −1−n and −n. At n=0 the
second component is a reference zero used only on low ticks. -/
def pair (T : Nat) : Nat → Nat → Duo
  | 0 => fun t => (lamp T t,false)
  | n+1 => fun t =>
    let c := pair T n t
    (localRule (pair T n (t+1)).1 c.1 c.2,c.1)

def wall (T t n : Nat) := (pair T n t).1

theorem edge (T t : Nat) : wall T t 0=lamp T t := rfl

theorem inverse (T t n : Nat) :
    localRule (wall T t (n+1)) (wall T t n) (pair T n t).2=wall T (t+1) n := by
  simp only [wall,pair,localRule]
  cases (pair T n (t+1)).1 <;> cases (pair T n t).1 <;> cases (pair T n t).2 <;> rfl

theorem return_pair (T n t : Nat) (_p : 0<T) : pair T n (t+T)=pair T n t := by
  induction n generalizing t with
  | zero => simp [pair,lamp,Nat.add_mod_right]
  | succ n ih => simp only [pair,show t+T+1=t+1+T by omega,ih]

theorem restored (T n : Nat) (p : 0<T) : wall T T n=wall T 0 n := by
  simpa [wall] using congrArg Prod.fst (return_pair T n 0 p)

private def pack (f : Nat → Duo) : Nat → Nat
  | 0 => 0
  | n+1 => 4*pack f n+2*(f n).1.toNat+(f n).2.toNat

private theorem bound (f : Nat → Duo) (n : Nat) : pack f n<4^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,Nat.pow_succ]
    cases (f n).1 <;> cases (f n).2 <;> simp [Bool.toNat] <;> omega

private theorem unpack {f g : Nat → Duo} {n : Nat} (e : pack f n=pack g n)
    (i : Nat) (h : i<n) : f i=g i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pack,pack] at e
    have z : pack f n=pack g n ∧ f n=g n := by
      rcases a : f n with ⟨u,v⟩
      rcases b : g n with ⟨x,y⟩
      cases u <;> cases v <;> cases x <;> cases y <;>
        simp [a,b,Bool.toNat] at e ⊢ <;> omega
    by_cases k : i=n
    · exact k.symm ▸ z.2
    exact ih z.1 (by omega)

private theorem recover {T i j : Nat} (p : 0<T)
    (e : pack (pair T i) T=pack (pair T j) T) : pair T i=pair T j := by
  funext t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : t<T
    · exact unpack e t h
    have a := return_pair T i (t-T) p
    have b := return_pair T j (t-T) p
    rw [Nat.sub_add_cancel (by omega : T≤t)] at a b
    rw [a,b,ih _ (by omega)]

/-- Searching at most 4^T+1 adjacent pairs finds a fixed left tail
independent of the input and future gate results. -/
theorem tail (T : Nat) (p : 0<T) :
    ∃ a d : Nat, 0<d ∧ a+d≤4^T ∧
      ∀ k t : Nat, wall T t (a+k+d)=wall T t (a+k) := by
  obtain ⟨i,j,h,b,e⟩ := Cascade.duplicate (4^T)
    (fun n => pack (pair T n) T) (fun n => bound (pair T n) T)
  have r := recover p e
  refine ⟨i,j-i,by omega,by omega,?_⟩
  intro k t
  have s : pair T (j+k)=pair T (i+k) := by
    induction k with
    | zero => exact r.symm
    | succ k ih => rw [←Nat.add_assoc,←Nat.add_assoc,pair,pair,ih]
  rw [show i+k+(j-i)=j+k by omega,wall,wall,s]

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture

import Rule30.Locality

/-!
An ordinary period-141 line. One departure at its designated phase
advances three sites west every six ticks. Every bit farther east can
be arbitrary. At all intermediate ticks no earlier change reaches a
station three or more sites to the west.
-/
namespace Rule30.ForwardLoom.Corridor

def raw : Nat := 0x1eb160453661dba76491727ff63f00268300
def base (i : Int) := raw.testBit ((70+i)%141).toNat
def wall (j : Int) : Row := fun i => base (i-j)

/-- The physical signal is the first difference with the periodic
background. Its wake is completely unrestricted. -/
structure Pulse (x : Row) (j : Int) : Prop where
  west : ∀ i<j, x i=wall j i
  change : x j=true

variable {x : Row} {j : Int}

theorem period (i k : Int) (e : i%141=k%141) : base i=base k := by
  unfold base
  rw [show (70+i)%141=(70+k)%141 by omega]

theorem update (j : Int) : step (wall j)=wall (j+23) := by
  have check : ∀ d : Fin 141,
      localRule (base (d.val-1)) (base d.val) (base (d.val+1))=base (d.val-23) := by
    decide +kernel
  funext i
  let v : Fin 141 := ⟨((i-j)%141).toNat,by omega⟩
  have d : (v.val:Int)=(i-j)%141 := by dsimp [v];omega
  rw [step,wall,wall,wall,wall,period _ (v.val-1) (by omega),
    period (i-j) v.val (by omega),period (i+1-j) (v.val+1) (by omega),
    period (i-(j+23)) (v.val-23) (by omega)]
  exact check v

theorem travel (t : Nat) (j : Int) : run (wall j) t=wall (j+23*↑t) := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    rw [run,ih,update,show j+23*↑t+23=j+23*↑(t+1:Nat) by omega]

private def exampleRow (z : Nat) : Row := fun i =>
  if i<0 then base i else if i=0 then true else z.testBit (i-1).toNat

private theorem check : ∀ z : Fin 8, ∀ t : Fin 7, ∀ k : Fin 4,
    run (exampleRow z.val) t.val ((k.val:Int)-6)=
      if t.val=6 ∧ k.val=3 then true else base ((k.val:Int)-6-23*↑t.val) := by
  decide +kernel

theorem translate (x : Row) (j : Int) (t : Nat) (i : Int) :
    run (fun k => x (k-j)) t i=run x t (i-j) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [run,run,step,step,ih,ih,ih,show i-1-j=i-j-1 by omega,show i+1-j=i-j+1 by omega]

theorem Pulse.segment (h : Pulse x j) (t : Nat) (ht : t≤6) (i : Int) (hi : i≤j-3) :
    run x t i=(if t=6 ∧ i=j-3 then true else wall (j+23*↑t) i) := by
  by_cases far : i<j-6
  · rw [if_neg (by omega),←travel]
    exact light_cone (fun k _ hk => h.west _ (by omega))
  let a := x (j+1)
  let b := x (j+2)
  let c := x (j+3)
  let z : Fin 8 := ⟨a.toNat+2*b.toNat+4*c.toNat,by
    have := Bool.toNat_le a
    have := Bool.toNat_le b
    have := Bool.toNat_le c
    omega⟩
  have ext (u : Int) (hu : u≤j+3) : x u=exampleRow z.val (u-j) := by
    rw [exampleRow]
    by_cases lo : u<j
    · rw [if_pos (by omega)]
      exact h.west u lo
    rw [if_neg (by omega)]
    by_cases e : u=j
    · rw [if_pos (by omega),e,h.change]
    rw [if_neg (by omega)]
    rcases (show u=j+1 ∨ u=j+2 ∨ u=j+3 by omega) with rfl|rfl|rfl
    · rw [show (j+1-j-1).toNat=0 by omega]
      change a=(a.toNat+2*b.toNat+4*c.toNat).testBit 0
      cases a <;> cases b <;> cases c <;> decide
    · rw [show (j+2-j-1).toNat=1 by omega]
      change b=(a.toNat+2*b.toNat+4*c.toNat).testBit 1
      cases a <;> cases b <;> cases c <;> decide
    rw [show (j+3-j-1).toNat=2 by omega]
    change c=(a.toNat+2*b.toNat+4*c.toNat).testBit 2
    cases a <;> cases b <;> cases c <;> decide
  have e : run x t i=run (fun u => exampleRow z.val (u-j)) t i :=
    light_cone (fun u _ hu => ext u (by omega))
  rw [e,translate]
  have q := check z ⟨t,by omega⟩ ⟨(i-j+6).toNat,by omega⟩
  dsimp only at q
  rw [show (↑(i-j+6).toNat:Int)-6=i-j by omega,
    show i-j-23*↑t=i-(j+23*↑t) by omega] at q
  rw [q,wall]
  split <;> split <;> first | rfl | omega

theorem Pulse.next (h : Pulse x j) : Pulse (run x 6) (j-3) := by
  constructor
  · intro i hi
    rw [h.segment 6 (by decide) _ (by omega),if_neg (by omega),wall,wall]
    apply period
    omega
  rw [h.segment 6 (by decide) _ (by omega),if_pos (by omega)]

theorem Pulse.flight (h : Pulse x j) (n : Nat) :
    Pulse (run x (6*n)) (j-3*↑n) := by
  induction n with
  | zero => simpa [run] using h
  | succ n ih =>
    rw [Nat.mul_succ,run_add,show j-3*↑(n+1:Nat)=j-3*↑n-3 by omega]
    exact ih.next

theorem Pulse.before (h : Pulse x j) (n t : Nat) (ht : t<6*n)
    (i : Int) (hi : i≤j-3*↑n) : run x t i=wall (j+23*↑t) i := by
  have g := (h.flight (t/6)).segment (t%6) (by omega) i (by omega)
  rw [if_neg (by omega),←run_add,show 6*(t/6)+t%6=t by omega] at g
  rw [g,wall,wall]
  apply period
  omega

end Rule30.ForwardLoom.Corridor

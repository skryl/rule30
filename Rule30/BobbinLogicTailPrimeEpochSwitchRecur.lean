import Rule30.BobbinLogicTailPrimeEpochSwitchLiteral

/-!
A recurrent counter and a test of its current pair at any chosen
rank of one fixed reference register. Every initial counter value is
available with a common earlier history. At and beyond the target,
all data is unrestricted. For finite loads the target and arbitrarily
many further live digits remain on the very same orbit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

def entry (s : Tape) (i k : Nat) := atGate s (2^i*k) i

theorem entry_next (s : Tape) (i k : Nat) :
    advance (entry s i k) i=entry s i (k+1) := by
  rw [entry,next_gate,entry,atGate,atGate,Chain.gap,Nat.mul_succ]
  rw [show 2^i*k+(Chain.delay i+2^i)=2^i*k+2^i+Chain.delay i by omega]

def counter (s : Tape) (R : Nat → Nat) (i : Nat) := (s (R i),s (R (i+1)))

def Device (s : Tape) (R : Nat → Nat) (i : Nat) (u : Nat → Bool) (g : Chain.Signs) :=
  read s=initial false ∧ ∀k,
    let a := entry s i k
    let b := entry s i (k+1)
    let x := a (R i)
    let y := a (R (i+1))
    Chain.Past (bank s R) i (2^i*k) u ∧ Same (R i) b a ∧
    counter b R i=count g.a (counter a R i) ∧
    b (R (i+2))=(a (R (i+2)) ^^ (g.z ^^ ((x ^^ g.l) && (y ^^ g.r))))

def FiniteLoad (s : Tape) := ∃n,∀j>n,s j=false

def Plenty (s : Tape) (R : Nat → Nat) (i : Nat) :=
  ∃L : Nat → Nat,L 0=R i ∧ L 1=R (i+1) ∧ L 2=R (i+2) ∧
    (∀j,L j<L (j+1)) ∧ ∀ (m : Nat) (v : Fin m → Bool),∃p<2^m,∀k,
      (∀j : Fin m,entry s i k (L j.val)=v j) ↔ k%2^m=p

variable {s w a : Tape} {d i k m n q : Nat} {R : Nat → Nat} {u : Nat → Bool}

theorem Digit.agree (p : Digit false s k n) (e : Same n w s) : Digit false w k n := by
  have t := (retained false _ _ (time (2^k)) _).mpr e
  refine ⟨t.trans (p.1.trans e.symm),?_⟩
  change data false w (time (2^k)) n≠w n
  rw [generated e]
  exact (show ∀a b c : Bool,c≠b → (a ^^ (b ^^ c))≠a by decide) _ _ _ p.2

theorem Digit.shifted (p : Digit false s k n) (q : Nat) :
    Digit false (program s q) k n := by
  have e := p.during (16*q)
  rw [Nat.add_comm (16*q),iterate] at e
  exact e

private theorem edge_of {t : Tape} (h : t 0=true) (f : ∀j>n,t j=false) :
    ∃d,Edge t d := by
  induction n with
  | zero => exact ⟨0,h,f⟩
  | succ n ih =>
    cases e : t (n+1) with
    | true => exact ⟨n+1,e,f⟩
    | false =>
      apply ih
      intro j l
      by_cases g : j=n+1
      · rwa [g]
      exact f j (by omega)

private theorem load_edge (h : read (cut a n w)=initial false) (f : FiniteLoad w) :
    ∃d,Edge (cut a n w) d := by
  obtain ⟨k,l⟩ := f
  refine edge_of (n:=n+k) (congrArg State.select h) ?_
  intro j g
  rw [cut,if_neg (by omega),l _ (by omega)]

/-- Higher positions may depend on the suffix. The same three
    positions always begin the extended register. -/
theorem Tower.plenty (h : Tower s d R) (q : Nat)
    (p : Same (R (i+2)) w (program s q)) (e : Edge w n) : Plenty w R i := by
  obtain ⟨L,_,l,r⟩ := hierarchy e false
  have fix (j : Nat) (b : j≤2) : L (4+i+j)=R (i+j) := by
    rw [Nat.add_assoc]
    have g : Same (R (i+j)) w (program s q) :=
      fun k m => p k (Nat.lt_of_lt_of_le m (h.order (by omega)))
    exact (r _).unique (((h.level _).shifted q).agree g)
  refine ⟨fun j => L (4+i+j),fix 0 (by decide),fix 1 (by decide),fix 2 (by decide),
    fun j => l (4+i+j),?_⟩
  intro m v
  have z := Switch.digits r (stage (Chain.delay i)) (4+i)
  obtain ⟨b,t,g⟩ := z.find m v
  refine ⟨b,t,fun k => ?_⟩
  have f := z.exact m k b
  rw [g,Nat.mod_eq_of_lt t,funext_iff] at f
  have a : entry w i k=visit false w (stage (Chain.delay i)+2^(4+i)*k) := by
    rw [entry,atGate,show stage (2^i*k+Chain.delay i)=stage (Chain.delay i)+2^(4+i)*k by
      unfold stage
      rw [Nat.pow_add,show 2^4=16 by decide,Nat.mul_assoc,Nat.mul_add 16]
      omega]
  rw [a]
  exact f

private theorem match_entry (p : Same n w (program s q)) (i k : Nat) :
    Same n (entry w i k) (atGate s (q+2^i*k) i) := by
  have e : Same n (visit false w (stage (2^i*k+Chain.delay i)))
      (visit false (program s q) (stage (2^i*k+Chain.delay i))) :=
    (retained false _ _ _ _).mpr p
  rw [program_stage,←Nat.add_assoc] at e
  exact e

private theorem match_past (h : Tower s d R) (p : Same (R (i+2)) w (program s q))
    (a : Chain.Past (bank s R) i q u) (k : Nat) :
    Chain.Past (bank w R) i (2^i*k) u := by
  intro j l
  have e : Chain.changed (bank (program s q) R) j (2^i*k)=
      Chain.changed (bank s R) j (q+2^i*k) := by
    simp only [Chain.changed,Chain.view,bank,program_stage,Nat.add_assoc]
  rw [h.change_same (n:=i+2) (by omega : j<i+2) p,e,(Chain.decisions h.digits).fixed l]
  exact a j l

theorem same_device (h : Tower s d R) {g : Chain.Signs}
    (p : Same (R (i+2)) w (program s q)) (a : Chain.Past (bank s R) i q u)
    (c : ∀t,Chain.Past (bank s R) i t u → Chain.Step (bank s R) i t g) :
    Device w R i u g := by
  have z := h.order (Nat.zero_le (i+2))
  rw [h.low] at z
  refine ⟨(read_same (fun k l => p k (by omega))).trans (h.reset q),fun k => ?_⟩
  have b : Chain.Past (bank s R) i (q+2^i*k) u := by
    intro j l
    rw [(Chain.decisions h.digits).fixed l]
    exact a j l
  have f := h.suffix (match_entry p i k) (from_gate h (c _ b) rfl rfl)
  dsimp only [Writes] at f
  rw [entry_next] at f
  obtain ⟨x,y,v,r,m,t⟩ := f
  rw [←x] at r
  rw [←x,←y] at m t
  exact ⟨match_past h p a k,v,Prod.ext
    ((show ∀a b : Bool,a≠b → a=(!b) by decide) _ _ r) m,t⟩

/-- Every rank admits all four counter states with the same earlier
    schedule. One fixed cadence drives both decisions and the target
    forever. No later operation or cell values are supplied. -/
theorem Tower.recurrent (h : Tower s d R) (i : Nat) (u : Nat → Bool) :
    ∃g,∀x y : Bool,∃q<2^(i+2),∀tail,
      let w := cut (program s q) (R (i+2)) tail
      counter (entry w i 0) R i=(x,y) ∧
      (∀j,w (R (i+2)+j)=tail j) ∧ Device w R i u g ∧
      (FiniteLoad tail → Plenty w R i) := by
  obtain ⟨g,c,f⟩ := h.live i u
  refine ⟨g,fun x y => ?_⟩
  obtain ⟨q,l,r⟩ := f 2 (fun j => if j=0 then x else y)
  obtain ⟨v,z⟩ := (r q).mpr (Nat.mod_eq_of_lt l)
  refine ⟨q,l,fun tail => ?_⟩
  have p := cut_prefix (program s q) (R (i+2)) tail
  have a := match_entry p i 0
  rw [Nat.mul_zero,Nat.add_zero] at a
  have b := same_device h p v c
  refine ⟨Prod.ext ?_ ?_,cut_tail _ _ _,b,fun e => ?_⟩
  · exact (a _ (Nat.lt_trans (h.grows i) (h.grows (i+1)))).trans (z 0 (by decide))
  · exact (a _ (h.grows (i+1))).trans (z 1 (by decide))
  obtain ⟨n,o⟩ := load_edge b.1 e
  exact h.plenty q p o

end Field.Pair.Prime.Epoch.Half.Memory.Switch
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel

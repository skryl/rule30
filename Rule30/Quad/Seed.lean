import Rule30.Quad.Station

/-!
The same periodic background works for every finite right-hand input.
The first observation can be any Boolean function of the returning
bit and site 18. All further reads use the current row without edits.
-/
namespace Rule30.Quad.Station
open ReturnMemory (Out outgoing)
open Center.Reverse (word short)
open Center (word_bit)
open Probe (event test)

def carrier (b : Bool) : Nat := 4521+4*(!b).toNat
def payload (b : Bool) (u : Nat) := carrier b ||| (u <<< 13)
def seed (p : Processor) (b : Bool) (u : Nat) : Row := fun i =>
  if i≤0 then wire p (-i).toNat else (payload b u).testBit (i-1).toNat

private theorem bound : ∀ b, carrier b<2^13 ∧ (outgoing b).testBit (carrier b) = true :=
  by decide +kernel

theorem tail (p : Processor) :
    ∃ a k : Nat, 0<k ∧ a+k ≤ (device p).state.count ∧ ∀ b u,
      (∀ i≤-(a:Int), seed p b u (i-k)=seed p b u i) ∧
      ∀ i : Int, i≥2+↑(payload b u).log2 → seed p b u i=false := by
  obtain ⟨a,k,pos,bd,h⟩ := (device p).periodic
  refine ⟨a,k,pos,bd,fun b u => ⟨?_,?_⟩⟩
  · intro i hi
    rw [seed,seed,if_pos (by omega),if_pos (by omega),
      show (-(i-↑k)).toNat=(-i).toNat+k by omega]
    exact h _ (by omega)
  intro i hi
  rw [seed,if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (show 0<2 by decide) (by omega)))

theorem prepared (p : Processor) (b : Bool) (u : Nat) : Ready (seed p b u) p b := by
  constructor
  · intro i
    rw [seed,if_pos (by omega),show (-(0-↑i:Int)).toNat=i by omega]
  have e : word (seed p b u) 1 13 = carrier b := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases small : i<13
    · rw [word_bit _ _ small,seed,if_neg (by omega),payload,
        show (1+↑i-1:Int).toNat=i by omega,Nat.testBit_or,Nat.testBit_shiftLeft,
        decide_eq_false (show ¬i≥13 by omega),Bool.false_and,Bool.or_false]
    have lo := Nat.pow_le_pow_right (show 0<2 by decide) (show 13≤i by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short _ _ _) lo),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (bound b).1 lo)]
  rw [Out,Center.Cycle.Member,Int.zero_add,e]
  exact (bound b).2

theorem every (p : Processor) (b : Bool) (u k : Nat) :
    let t := k*duration p
    let y := run (seed p b u) t
    Ready y p (response (seed p b u) p b k) ∧
    run (seed p b u) (t+35) 1 = event y 0 ∧
    ∀ i : Nat, i<p.length →
      run (seed p b u) (t+(45+p.ticks+(10*i+2))) (-↑p.length+i+1) = p.send (event y 0) := by
  have h := (prepared p b u).forever k
  exact ⟨h,by rw [run_add];exact h.read,fun i hi => by rw [run_add];exact h.flight i hi⟩

abbrev Table := Fin 16

/-- High bits of the initial word with bit 17 zero. -/
def shell (a : Table) :=
  ([0x10000,0x0,0x390000,0x58000,0x82000,0x2000,0x42000,0x6000,
    0x50000,0xcc000,0xf90000,0x1c90000,0x5c000,0xe000,0xf9c000,0xa000][a.val]?).getD 0

def key (a : Table) (f : Bool) := (shell a >>> 13) ||| (f.toNat <<< 4)
def init (p : Processor) (a : Table) (b f : Bool) := seed p b (key a f)
def gate (a : Table) (b f : Bool) := a.val.testBit (b.toNat + 2*f.toNat)

set_option maxRecDepth 5000 in
private theorem cases_ok : ∀ a : Table, ∀ b f : Bool,
    let n := payload b (key a f)
    n<2^36 ∧ n.testBit 2=(!b) ∧ n.testBit 17=f ∧ test n = gate a b f := by decide +kernel

theorem gate_ok (p : Processor) (a : Table) (b f : Bool) :
    init p a b f 3=(!b) ∧ init p a b f 18=f ∧ run (init p a b f) 35 1=gate a b f := by
  obtain ⟨bd,r,s,z⟩ := cases_ok a b f
  refine ⟨r,s,?_⟩
  have e : word (init p a b f) 1 36=payload b (key a f) := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases lo : i<36
    · rw [word_bit _ _ lo,init,seed,if_neg (by omega),show (1+↑i-1:Int).toNat=i by omega]
    have k := Nat.pow_le_pow_right (show 0<2 by decide) (show 36≤i by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short _ _ _) k),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bd k)]
  have g := (prepared p b (key a f)).read
  change run (init p a b f) 35 1=event (init p a b f) 0 at g
  rwa [event,Int.zero_add,e,z] at g

theorem inputs (p : Processor) (a : Table) (b f c g : Bool) (i : Int)
    (h : i≠3) (k : i≠18) :
    init p a b f i = init p a c g i := by
  rw [init,init,seed,seed]
  by_cases neg : i≤0
  · rw [if_pos neg,if_pos neg]
  rw [if_neg neg,if_neg neg]
  have sep : ∀ b c : Bool, ∀ i : Fin 13, i.val≠2 →
      (carrier b).testBit i.val = (carrier c).testBit i.val := by decide +kernel
  have first : (carrier b).testBit (i-1).toNat=(carrier c).testBit (i-1).toNat := by
    by_cases lo : (i-1).toNat < 13
    · exact sep b c ⟨_,lo⟩ (by dsimp;omega)
    have r := Nat.pow_le_pow_right (show 0<2 by decide) (Nat.le_of_not_gt lo)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (bound b).1 r),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (bound c).1 r)]
  have fresh (z : Bool) : z.toNat.testBit ((i-1).toNat-13-4) = false ∨ (i-1).toNat<17 := by
    by_cases lo : (i-1).toNat<17
    · exact .inr lo
    exact .inl (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show z.toNat<2^1 by cases z <;> decide)
      (Nat.pow_le_pow_right (show 0<2 by decide) (by omega))))
  simp only [payload,key,Nat.testBit_or,Nat.testBit_shiftLeft,first]
  by_cases lt : (i-1).toNat<17
  · rw [decide_eq_false (show ¬(i-1).toNat-13≥4 by omega)]
    simp
  rw [(fresh f).resolve_right lt,(fresh g).resolve_right lt]

end Rule30.Quad.Station

import Rule30.QueueVetoCrossResult

/-! The first tap distinguishing a genuine positive decision
from an empty tape is exactly J+6. This comparison works for any
wait and any hypothetical command row with an empty parse. -/
namespace Rule30.QueueVeto.Compare
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Tower.Sentry.Canal hiding First first
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Bobbin (rate socket program speed rpm)
open CyclicScan
set_option maxRecDepth 8192
namespace Board
variable (b : Board)
open Queue.Binary (bits)

theorem separation {j r n : Nat} {u : Word} (q : body u=2^r*(2*n+1)) (s : Nat) :
    Rightmost (frame (b.trial j u) s) (frame (b.trial j []) s)
      (b.baseClock.tap (j+(r+1))) := by
  apply Ruler.front
  have a : age j u=age j []+2^(j+(r+1))*(2*n+1) := by
    rw [age,age,body,q,Nat.pow_add,Nat.pow_succ',Nat.mul_assoc,←Nat.mul_add,
      Nat.mul_assoc]
    congr 1;omega
  rw [trial,trial,a]
  constructor
  · rw [b.baseClock.stride,decide_eq_true (show (2*n+1)%2=1 by omega)];simp
  exact b.baseClock.periodic _ _ _

theorem separateEmpty {w : Word} {m r n : Nat} {x : Row}
    (q : body (b.tape w)=2^r*(2*n+1))
    (l : b.index+(r+1)<bits (b.clock w) m b.index [])
    (p : parse (b.clock w) m x b.index []=true)
    (e : ∀ j>(b.clock w).d, x j=(b.clock w).x j)
    {t : Nat} (a : b.tick w≤t) :
    Rightmost (frame b.line t) (frame x (t-b.tick w))
      (b.baseClock.tap (b.index+(r+1))) := by
  let k := b.index+(r+1)
  let v := bits (b.clock w) m b.index []
  let f := (b.clock w).offset (age b.index []) v
  have h (i : Int) (d : b.baseClock.tap k≤i) :
      x i=b.trial b.index [] i := by
    by_cases o : i≤(b.clock w).d
    · have z : (b.clock w).tap v<i := by
        rw [tap_eq]; exact Int.lt_of_lt_of_le (b.baseClock.decreasing l) d
      have g := b.trialParse w m b.index []
      exact (((b.clock w).band x ((b.clock w).row f) v).mp p _ z o).trans
        ((((b.clock w).band _ ((b.clock w).row f) v).mp g _ z o)).symm
    rw [e _ (by omega),trialHeader _ w _ _ _ (by omega)]
  have g := b.separation (j:=b.index) q (t-b.tick w)
  rw [b.passed a] at g
  constructor
  · rw [Ruler.same h _ _ (Int.le_refl _)];exact g.1
  intro i d
  rw [Ruler.same h _ _ (Int.le_of_lt d)]
  exact g.2 _ d

end Board
end Rule30.QueueVeto.Compare

namespace Rule30.QueueVeto.Clash
open Compare (Pairs same Board)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Bobbin (X Y)
open ForwardLoom.Bobbin.Fifo (State Digit Tape scan children send phase sweep printed load turn turns)
open ForwardLoom.Bobbin.Fifo.Clash (nums chunk tags)
open Rotor.Front.Pair.Compass.Queue.Binary (age body)
open Bobbin (program)
set_option maxRecDepth 8192
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Binary (parse bits capacity)
open Ruler (frame)

namespace Cut
variable (ps : Pairs) (k : Nat)

theorem lowDigits (g : Stops ps) :
    ∃ n, body ((board ps k).tape (input ps))=2^5*(2*n+1) := by
  change ∃ n, body (current ps (index ps.length)).tape=_
  have h := (measure ps).2.mp ((halts ps).mp g)
  rw [selected,tape,after,h,Nat.mul_zero,show low 0=[] from rfl,
    List.nil_append,List.append_assoc,Queue.Binary.appended,
    show pattern.length=32 from rfl,show body pattern=4296049696 from rfl]
  refine ⟨67125776+67108864*body (children (last ps)++children (remain ps)),?_⟩
  omega

theorem distinguish (g : Stops ps) (m : Nat) (x : Row) {t : Nat} (a : date ps≤t) :
    let b := board ps k
    let w := input ps
    let c := b.clock w
    parse c m x b.index []=true →
    (∀ i>c.d, x i=c.x i) →
    Rightmost (frame b.line t) (frame x (t-date ps)) (c.tap (b.index+6)) := by
  intro b w c p e
  obtain ⟨n,q⟩ := lowDigits ps k g
  have l : b.index+6<bits c m b.index [] := by
    have h := Queue.Binary.room (b.initialAge w) m
    rw [show w=input ps from rfl,inputLength,capacity,Nat.zero_mul] at h
    unfold bits capacity c w
    omega
  rw [show c=b.clock w from rfl,b.tap_eq,←genuine ps k]
  apply b.separateEmpty q l p e
  exact Nat.le_trans (Nat.le_of_eq (genuine ps k)) a

theorem boundary (g : Stops ps) (m j : Nat) {t : Nat} (a : date ps≤t) (d : Int) :
    let b := board ps k
    let w := input ps
    let c := b.clock w
    d≤b.pin →
    ((∃ x, parse c m x j []=true ∧ (∀ i>c.d, x i=c.x i) ∧
      ∀ i, d≤i → i≤c.d → frame x (t-date ps) i=frame b.line t i) ↔
    j=b.index ∧ c.tap (b.index+6)<d) := by
  intro b w c l
  constructor
  · rintro ⟨x,p,e,q⟩
    have h : b.tick w=date ps := genuine ps k
    have z : b.Delayed w m (frame b.line t) t j [] := by
      refine ⟨x,p,e,?_⟩
      intro i f y
      rw [h];exact q i (Int.le_trans l f) y
    have r : j=b.index := b.address (Nat.le_trans (Nat.le_of_eq h) a) (fun _ _ => rfl) z
    refine ⟨r,Int.lt_of_not_ge ?_⟩
    intro u
    rw [r] at p
    exact (distinguish ps k g m x a p e).1 (q _ u (by unfold Queue.Fast.Clock.tap;omega)).symm
  rintro ⟨r,f⟩
  rw [r]
  have p := b.trialParse w m b.index []
  have e := b.trialHeader w b.index []
  refine ⟨b.trial b.index [],p,e,?_⟩
  intro i h _
  exact ((distinguish ps k g m _ a p e).2 _ (Int.lt_of_lt_of_le f h)).symm

end Cut
end Rule30.QueueVeto.Clash

import Rule30.HiddenTileBufferCode

/-! The physical ripple carry reads least significant pairs first.
Each command is chosen from just one pair. The installer does not
propagate a carry, perform an addition, or compare the integers. -/
namespace Rule30.HiddenTile.Buffer
open Restart (Bits)
open Register (detector)

abbrev Digits := List (Bool × Bool)
def wire : Digits → Bits
  | [] => []
  | (a,b)::ds => a::b::wire ds

def encode (f : Bool × Bool → Command) : Bits → List Command
  | a::b::xs => f (a,b)::encode f xs
  | _ => []

def value : Bits → Nat
  | [] => 0
  | b::xs => b.toNat+2*value xs

def first (ds : Digits) := value (ds.map Prod.fst)
def second (ds : Digits) := value (ds.map Prod.snd)
def add (p : Bool × Bool) : Command := ⟨p.1 && p.2, !(p.1 || p.2)⟩
def order (p : Bool × Bool) : Command := add (p.1,!p.2)
def adder := code (encode add)
def comparison := code (encode order)

theorem encoded (f : Bool × Bool → Command) (ds : Digits) :
    encode f (wire ds)=ds.map f := by
  induction ds with
  | nil => rfl
  | cons p ds ih => obtain ⟨a,b⟩ := p;rw [wire,encode,List.map_cons,ih]

theorem overflow (ds : Digits) (e : Bool) :
    applyAll e (ds.map add)=true ↔ 2^ds.length≤first ds+second ds+e.toNat := by
  induction ds generalizing e with
  | nil => cases e <;> decide
  | cons p ds ih =>
    obtain ⟨a,b⟩ := p
    rw [List.map_cons,applyAll,ih,List.length_cons,Nat.pow_succ]
    simp only [first,second,List.map_cons,value]
    cases a <;> cases b <;> cases e <;> simp [Command.next,add] <;> omega

theorem greater (ds : Digits) (e : Bool) :
    applyAll e (ds.map order)=true ↔ second ds<first ds+e.toNat := by
  induction ds generalizing e with
  | nil => cases e <;> decide
  | cons p ds ih =>
    obtain ⟨a,b⟩ := p
    rw [List.map_cons,applyAll,ih]
    simp only [first,second,List.map_cons,value]
    cases a <;> cases b <;> cases e <;> simp [Command.next,order,add] <;> omega

theorem ripple (ds : Digits) (t : Nat) :
    detector.fires (run (adder.row (wire ds)) t) ↔
      t=read ds.length ∧ 2^ds.length≤first ds+second ds := by
  rw [adder,correct,encoded,List.length_map,overflow]
  simp

theorem compare (ds : Digits) (t : Nat) :
    detector.fires (run (comparison.row (wire ds)) t) ↔
      t=read ds.length ∧ second ds<first ds := by
  rw [comparison,correct,encoded,List.length_map,greater]
  simp

theorem carry (ds : Digits) :
    detector.eventually (adder.row (wire ds)) ↔ 2^ds.length≤first ds+second ds := by
  rw [adder,eventually,encoded,overflow]
  simp

theorem larger (ds : Digits) :
    detector.eventually (comparison.row (wire ds)) ↔ second ds<first ds := by
  rw [comparison,eventually,encoded,greater]
  simp

end Rule30.HiddenTile.Buffer

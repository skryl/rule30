import Rule30.DoubleTapeWavePanel

/-! A temporal tag on one fixed physical site. Before a command
reaches that site, the ten ticks 0011101110 occur only immediately
before the answer. The certificate covers the full periodic lower
background and the entire finite suffix of the zero profile. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave
open Ruler
open Rule30.Plan.Packed (ones ones_bit)
set_option Elab.async false

def tag (x : Row) (site : Int) (t : Nat) :=
  ∀ i<10, run x (t+i) site=(476:Nat).testBit i

private def sampleWord := 0xdba13d6ba7b3 ||| (Direction.Cascade.key <<< 48)

private def marks : Nat → Nat
  | 0 => 0
  | n+1 => (marks n <<< 8) ||| 128

private def candidates (r : Nat) : Nat → Nat
  | 0 => ones 4352
  | n+1 =>
    let z := evolve sampleWord (r+n) <<< (r+n)
    (if (476:Nat).testBit n then z else z ^^^ ones 4352) &&& candidates r n

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem check (r : Fin 8) :
    candidates r.val 10 &&& marks 542=(if r.val=7 then 2^4335 else 0) := by
  decide +revert +kernel

private theorem exactTag (i : Fin 10) :
    (evolve sampleWord (7+i.val)).testBit (4335-(7+i.val))=(476:Nat).testBit i.val := by
  decide +revert +kernel

private theorem marked (d n : Nat) (hi : d<n) : (marks n).testBit (8*d+7)=true := by
  induction n generalizing d with
  | zero => omega
  | succ n ih =>
    rw [marks,Nat.testBit_or,Nat.testBit_shiftLeft]
    cases d with
    | zero => rfl
    | succ d =>
      rw [decide_eq_true (by omega : 8≤8*(d+1)+7),
        show 8*(d+1)+7-8=8*d+7 by omega,ih _ (by omega)]
      rfl

private theorem found (r i n : Nat) (lo : r+n≤i) (hi : i<4352)
    (e : ∀ u<n, (evolve sampleWord (r+u)).testBit (i-(r+u))=(476:Nat).testBit u) :
    (candidates r n).testBit i=true := by
  induction n with
  | zero => rw [candidates,ones_bit,decide_eq_true hi]
  | succ n ih =>
    rw [candidates,Nat.testBit_and,ih (by omega) (fun _ h => e _ (by omega)),Bool.and_true]
    split
    · rw [Nat.testBit_shiftLeft,decide_eq_true (by omega : r+n≤i),Bool.true_and,e _ (by omega)]
      assumption
    rw [Nat.testBit_xor,Nat.testBit_shiftLeft,decide_eq_true (by omega : r+n≤i),Bool.true_and,
      e _ (by omega),ones_bit,decide_eq_true hi]
    simp_all

set_option exponentiation.threshold 5000 in
private theorem tested (r d : Nat) (hi : r<8) (lo : 2≤d) (bound : d≤540) :
    (∀ i<10, (evolve sampleWord (r+i)).testBit (4351-8*d-(r+i))=(476:Nat).testBit i) ↔
    d=2 ∧ r=7 := by
  constructor
  · intro e
    have cert := check ⟨r,hi⟩
    dsimp only at cert
    have a : (candidates r 10 &&& marks 542).testBit (4351-8*d)=true := by
      rw [Nat.testBit_and,found _ _ _ (by omega) (by omega) e,
        show 4351-8*d=8*(543-d)+7 by omega,marked _ _ (by omega)]
      rfl
    rw [cert] at a
    split at a
    · rw [Nat.testBit_two_pow,decide_eq_true_eq] at a
      omega
    simp at a
  rintro ⟨rfl,rfl⟩ i hi
  exact exactTag ⟨i,hi⟩

private theorem bits : Fits Direction.Cascade.ether (-4352) 4352 sampleWord := by
  apply Fits.join (m:=48) (n:=4304) (by
    intro i hi
    have h (i : Fin 48) :
        Direction.Cascade.ether (-4352+i.val)=(0xdba13d6ba7b3:Nat).testBit i.val := by
      decide +revert +kernel
    exact h ⟨i,hi⟩) _ (by decide)
  intro i hi
  rw [Direction.Cascade.ether,if_neg (by omega),
    show ((-4352:Int)+↑(48:Nat)+i+4304).toNat=i by omega]

private def index (d : Nat) := if d<33 then d else (d-33)%508+33

theorem sync {x : Row} (a : Int) (d r : Nat) (lo : 2≤d) (hi : r<8)
    (h : ∀ i, a-8*d-17≤i → i≤a-8*d+15 → x i=Direction.Cascade.profile a i) :
    tag x (a-8*d-1) r ↔ d=2 ∧ r=7 := by
  let c := index d
  have bound : 2≤c ∧ c≤540 ∧ (c=2 ↔ d=2) := by unfold c index;split <;> omega
  let site := a-8*d-1
  let m := 4351-8*c
  let b := site-m
  let z : Row := fun j => sampleWord.testBit (j-b).toNat
  have p : Packed z b sampleWord := by
    intro k
    unfold z
    rw [show (b+k-b).toNat=k by omega]
  have same (j : Int) (low : site-16≤j) (high : j≤site+16) : x j=z j := by
    have lt : (j-b).toNat<4352 := by unfold b m;omega
    unfold z
    rw [←bits _ lt,show (-4352:Int)+↑(j-b).toNat=j-b-4352 by unfold b m;omega,
      h _ (by unfold site at *;omega) (by unfold site at *;omega),Direction.Cascade.profile]
    by_cases early : d<33
    · have eq : c=d := if_pos early
      rw [show j-b-4352=j-a by unfold b m site;omega]
    unfold site at low high
    have e : c=(d-33)%508+33 := if_neg early
    rw [Direction.Cascade.ether.periodic _ (by omega),
      Direction.Cascade.ether.periodic _ (by unfold b m site;omega),
      show (j-b-4352+4304)%4064=(j-a+4304)%4064 by unfold b m site;omega]
  have read (i : Nat) (lt : i<10) :
      run x (r+i) site=(evolve sampleWord (r+i)).testBit (m-(r+i)) := by
    rw [←p.after,show b+↑(m-(r+i):Nat)=site-↑(r+i:Nat) by unfold b m;omega]
    have eq : frame x (r+i) (site-↑(r+i:Nat))=frame z (r+i) (site-↑(r+i:Nat)) :=
      light_cone (fun _ _ _ => same _ (by omega) (by omega))
    rw [←eq,frame,Int.sub_add_cancel]
  rw [←bound.2.2,←tested _ _ hi bound.1 bound.2.1]
  exact forall_congr' fun i => forall_congr' fun lt =>
    iff_of_eq (congrArg (fun a => a=(476:Nat).testBit i) (read i lt))

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave

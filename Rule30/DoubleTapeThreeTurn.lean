import Rule30.DoubleTapeThreePhase

/-!
Three incoming words drive the stationary trit. The permutation
(210) and the non-injective map (211) differ in just the last bit.
The initial overlap and the recovered marker are certified for all
higher continuations. The stride strings specify a proof schedule,
not extra cells or external interventions.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three
open Ruler Receiver.Wave.Dispatch
open Rule30.Plan.Packed (pack pack_bit pack_lt ones ones_bit)
set_option Elab.async false
set_option exponentiation.threshold 512

abbrev Key := Fin 3

def code (k : Key) := [38156294,5687143,39241575][k.val]!
def next (k : Key) (q : State) : State :=
  ([1,2,0, 2,1,0, 2,1,1] : List State)[3*k.val+q.val]!
def start (k : Key) (q : State) :=
  [323,325,240, 352,296,249, 352,287,287][3*k.val+q.val]!
def lag (k : Key) (q : State) :=
  [53,62,134, 32,83,124, 32,93,93][3*k.val+q.val]!
def rounds (k : Key) (q : State) :=
  [35,34,27, 37,32,28, 37,31,31][3*k.val+q.val]!
private def plan (k : Key) (q : State) := Rule30.Stride.parse
  (["3113333333333333333","133133331333333331313","333333333313333333333313133113333333333333",
    "113333333333","1333133133333133333133333333","13333333333133333331331333333333333333",
    "311333333333","13333313331311333333333333333331","3333333333333333333333333"][3*k.val+q.val]!)

def card (k : Key) : Row := fun i =>
  if i< -28 then stock 0 i else (code k).testBit (i+28).toNat
def shield (x : Row) : Row := fun i => if i< -406 then stock 0 i else x i
def Drive (x : Row) (k : Key) :=
  ∀ i : Int, -406≤i → i< -2 → x i=card k i

variable {x : Row} {k : Key} {q : State}

theorem shield.high (x : Row) (t : Nat) (i : Int) (lo : -406≤i) :
    frame x t i=frame (shield x) t i :=
  same (a:=-406) (fun _ _ => (if_neg (by omega)).symm) _ i lo

theorem Drive.pre (d : Drive x k) (i : Int) (hi : i< -28) : shield x i=stock 0 i := by
  rw [shield]
  split
  · rfl
  rw [d i (by omega) (by omega),card,if_pos hi]

private def pin (k : Key) := pack (fun i => card k (-406+i)) 404
private def initial (k : Key) (q : State) := pin k ||| (raw q <<< 404)
private def reloaded (k : Key) (q : State) :=
  (evolve (initial k q) (age q) &&& ones 404) ||| (held q <<< 404)
private def lead (k : Key) (q : State) :=
  pack (fun i => stock (lag k q) (-406+i)) (start k q)
private def goal (k : Key) (q : State) := lead k q ||| (17 <<< start k q)
private def check (k : Key) (q : State) :=
  404≤Quick.clear (initial k q) (404+width q) (age q) ∧
  age q+Rule30.Stride.elapsed (plan k q)=lag k q ∧
  Rule30.Stride.checkSteps (goal k q) (start k q+5)
    (404+span q) (reloaded k q) (plan k q)=true

private instance (k : Key) (q : State) : Decidable (check k q) := by
  unfold check;infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem table (k : Key) (q : State) : check k q := by decide +revert +kernel

theorem params (k : Key) (q : State) :
    lag k q≤134 ∧ (95+(-406+(start k q:Int))+11*lag k q)%101=90 ∧
    lag k q+10*(rounds k q-1)=394-(next k q).val ∧
    -406+(start k q:Int)-9*↑(rounds k q-1:Nat)= -400+11*(next k q).val := by
  decide +revert +kernel

private theorem placed (d : Drive x k) (h : Mode x q) :
    Fits (shield x) (-406) (404+width q) (initial k q) := by
  have a : Fits (shield x) (-406) 404 (pin k) := by
    intro i hi
    rw [pin,pack_bit,decide_eq_true hi,Bool.true_and,shield,if_neg (by omega)]
    exact d _ (by omega) (by omega)
  exact a.join (h.copy (y:=shield x) (fun i hi => if_neg (by omega))).now (pack_lt _ _)

private theorem impact (d : Drive x k) (h : Mode x q) :
    Fits (frame (shield x) (lag k q)) (-406) (start k q+5) (goal k q) := by
  obtain ⟨wide,eq,cert⟩ := table k q
  have f := Quick.reveal (placed d h) (age q)
  have low : Fits (frame (shield x) (age q)) (-406) 404
      (evolve (initial k q) (age q) &&& ones 404) := by
    intro i hi
    rw [Nat.testBit_and,ones_bit,decide_eq_true hi,Bool.and_true]
    exact f i (by omega)
  have aligned := low.join
    (h.copy (y:=shield x) (fun i hi => if_neg (by omega))).later
    (Nat.lt_of_le_of_lt Nat.and_le_right (by decide : ones 404<2^404))
  have result := Rule30.Stride.sound (r:=frame (shield x) (age q)) (i:=-406)
    (fun j hj => (aligned j hj).symm) cert
  rw [←eq,Ruler.add]
  intro i hi
  rw [frame,show (-406:Int)+↑i+↑(Rule30.Stride.elapsed (plan k q))=
    -406+↑(Rule30.Stride.elapsed (plan k q))+↑i by omega]
  exact (result i hi).symm

theorem Drive.first (d : Drive x k) (h : Mode x q) :
    Lane .right (frame (shield x) (lag k q)) (lag k q) (-406+start k q) ∧
    Clean (shield x) 0 (lag k q) (-404) := by
  have bound := (params k q).1
  have low (u : Nat) (lt : u≤lag k q) (j : Int) (hi : j< -404+2) :
      frame (shield x) u j=stock u j := by
    rw [←Nat.zero_add u,←phase,Nat.zero_add]
    exact light_cone (fun _ _ _ => d.pre _ (by omega))
  obtain ⟨before,head⟩ := (impact d h).split (pack_lt _ _)
  refine ⟨⟨(params k q).2.1,Stride.head head,?_⟩,?_⟩
  · intro i hi
    rw [Bool.false_and,Bool.xor_false]
    by_cases lo : i< -406
    · exact low _ (Nat.le_refl _) _ (by omega)
    have e := before (i+406).toNat (by omega)
    rwa [lead,pack_bit,decide_eq_true (by omega),Bool.true_and,
      show (-406:Int)+↑(i+406).toNat=i by omega] at e
  intro u hu i hi
  rw [Nat.zero_add]
  exact low _ (by omega) i hi

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three

import Rule30.TrackRibbonGate

/-! An intervention at one generated copy. For initial packet zero
and a literal one, this changes the effective command to zero once.
The certificate covers every possible continuation on the right. -/
namespace Rule30.TrackRibbon
open Packet (Has evolve agree)
open Recurrent (frame toggle)
open Plan.Packed (pack pack_bit pack_lt join)
open Rule30.Two.Feedback.Control
open Rule30.Two.Feedback.Five (code Live commands load)
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2500

def cut (x : Row) := toggle (run x 2) 1
def damage (a : Nat) := a ^^^ (2^18)

variable {x y : Row} {u : List Bool}

theorem changed (x : Row) (i : Int) : cut x i ≠ run x 2 i ↔ i=1 := by
  by_cases b : i=1 <;> simp [cut,toggle,b]

theorem damaged {n a : Nat} (h : Has (run x 2) (-17) n a) : Has (cut x) (-17) n (damage a) := by
  intro i l
  rw [damage,Nat.testBit_xor,Nat.testBit_two_pow,h i l,cut,toggle]
  split
  · rw [decide_eq_true (by omega),Bool.xor_true]
  rw [decide_eq_false (by omega),Bool.xor_false]

private abbrev mark := evolve (localData true 0) 2

theorem local_cut (h : Live x (true::u) y 0) :
    let r := cut x
    (r (-1),r 0,r 1,run r 1 1,run r 1 (-1),run r 4 0)=(true,true,false,false,true,true) := by
  have d := damaged ((covered h).after (m:=23) 2 (by decide))
  have e := d.after (m:=21) 1 (by decide)
  have f := d.after (m:=15) 4 (by decide)
  let k := damage mark
  have z : (k.testBit 16,k.testBit 17,k.testBit 18,(evolve k 1).testBit 17,
      (evolve k 1).testBit 15,(evolve k 4).testBit 13)=(true,true,false,false,true,true) :=
    by unfold k;decide +kernel
  rw [←z]
  unfold k mark
  rw [d 16 (by decide),d 17 (by decide),d 18 (by decide),
    e 17 (by decide),e 15 (by decide),f 13 (by decide)]
  rfl

private theorem west (h : Live x (true::u) y 0) (i : Int) (b : i<0) :
    run (cut x) 11 (i-6)=frame x 1 i := by
  have d : Has (run x 2) (-17) 23 mark := (covered h).after 2 (by decide)
  have old : Has (run (run x 2) 6) (-11) 10 (evolve mark 6) := d.after 6 (by decide)
  have new : Has (run (cut x) 6) (-11) 10 (evolve mark 6) :=
    ((damaged d).after (m:=11) 6 (by decide)).replace (by decide) (by decide +kernel)
  change _=run x 13 (i-6)
  rw [show 13=2+(6+5) by rfl,run_add,show 11=6+5 by rfl,
    run_add (cut x),run_add (run x 2)]
  apply light_cone
  intro j _ r
  by_cases l : j < -11
  · exact light_cone (fun k _ e => by rw [cut,toggle,if_neg (by omega)])
  let q := (j+11).toNat
  have v : q<10 := by unfold q;omega
  have z := (new q v).symm.trans (old q v)
  rwa [show -11+↑q=j by unfold q;omega] at z

private def expanded (a : Nat) := damage (evolve (join 1 27 (localData true 0) a) 2)

private theorem rescued (h : Live x (true::u) y 0) :
    Has (run (cut x) 11) (-6) 6 46 := by
  let f (i : Nat) := x (8+i)
  have ext : Has x 8 2 (pack f 2) := by
    intro i l
    simp [pack_bit,l,f]
  have a : Has (cut x) (-17) 25 (expanded (pack f 2)) :=
    damaged (((covered h).append ext).after 2 (by decide))
  have check : ∀i : Fin 4,
      Stride.checkSteps 46 6 25 (expanded i.val) (Stride.parse "31133")=true := by
    decide +kernel
  exact Stride.sound a (check ⟨_,pack_lt f 2⟩)

def resume (x : Row) : Row := fun i => run (cut x) 37 (i-18)

theorem restored (h : Live x (true::u) y 0) : Live (resume x) u y 3 := by
  let r : Row := fun i => run (cut x) 11 (i-6)
  let qs := [code false,code false]
  have a : Routing.Op.LeftEq r (Dense.load qs (load u y)) := by
    have w := h.base
    change Routing.Op.LeftEq x ((Dense.cmd (code true)).load (Dense.load qs (load u y))) at w
    have g := (Routing.Op.readied (o:=Dense.cmd (code true)) (Dense.shielded (by decide +kernel)) w).2
    intro i l
    rw [show r i=frame x 1 i from west h i l]
    have m := g i l
    change run x 13 (i+13-19)=_ at m
    rw [show i+13-19=i-6 by omega] at m
    exact m
  have t : Has r 0 6 46 := by
    intro i l
    rw [rescued h i l]
    unfold r;congr 1;omega
  have ok : Rule30.Two.Feedback.Five.check 3 qs [(9,"33313"),(8,"33313")] 6 46=true := by
    unfold qs;decide +kernel
  have b : qs.all Dense.safe=true := by
    have e := Rule30.Two.Feedback.Five.safe true
    rw [commands,List.all_cons,Bool.and_eq_true] at e
    exact e.2
  have g := Rule30.Two.Feedback.Five.run_all b a t ok
  have z : frame r qs.length=resume x := by
    funext i
    unfold frame r resume
    rw [Recurrent.translate,←run_add,show qs.length=2 from rfl]
    congr 1;omega
  rwa [z] at g

end Rule30.TrackRibbon

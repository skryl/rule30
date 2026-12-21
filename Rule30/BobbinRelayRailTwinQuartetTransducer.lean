import Rule30.BobbinRelayRailTwinQuartetRouting

/-!
All three-state transition tables with one score bit per source
state. For each table the five four-bit entries select a permutation
before each fold. The first, third and fifth folds can score.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Transducer
open Corner (image)
open Routing (fold score stage Device)
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 7600

abbrev State := Fin 3
abbrev Output := State × Bool
abbrev Entry := Fin 216
abbrev Rule := Bool → Bool → State → Output

def label : State → Label
  | 0 => .a
  | 1 => .b
  | _ => .c

def digit (o : Output) := o.1.val+3*o.2.toNat
def pack (f : State → Output) : Entry :=
  ⟨(digit (f 0)+6*digit (f 1)+36*digit (f 2))%216,by omega⟩

def get (t : Entry) (i : State) : Output :=
  let n := t.val/6^i.val
  (⟨n%3,by omega⟩,decide (3≤n%6))

theorem decode (f : State → Output) (i : State) : get (pack f) i=f i := by
  have t : ∀(x y z : State) (q r s : Bool),
      let a : Output := (x,q)
      let b : Output := (y,r)
      let c : Output := (z,s)
      let u := (⟨(digit a+6*digit b+36*digit c)%216,by omega⟩:Entry)
      get u 0=a ∧ get u 1=b ∧ get u 2=c := by
    decide +kernel
  have d := t (f 0).1 (f 1).1 (f 2).1 (f 0).2 (f 1).2 (f 2).2
  have e : ∀v : State,v=0 ∨ v=1 ∨ v=2 := by decide
  rcases e i with rfl|rfl|rfl
  · exact d.1
  · exact d.2.1
  exact d.2.2

def row : Nat → Nat
  | 0 => 0x430aa321ab210a9000364147606616660ba360ba22a5b014b6214b6a9476
  | 1 => 0x665aa365aa2a7a9121a5021a522a98621ab400aa010a9814766303616616
  | 2 => 0x88b6a032aa163a9895a8600a2660b2602aa48b6a063a9030a2495a8360b2
  | 3 => 0x760ba52a5b060ba514b6b9476414b6600aa410a9021ab030363661621476
  | 4 => 0x432aa363a928b6a000a2060b2295a8721ab510a9630aa614764661640036
  | 5 => 0x68b6a463a9002aa695a8760b2430a2765aa5a7a9065aa421a552a98321a5
  | 6 => 0x610a9421ab000aa766165147643036810a9030aa121ab666166003601476
  | 7 => 0x663a9402aa08b6a160b2630a2095a882a5b460ba160ba99476614b6814b6
  | 8 => 0x8a7a9465aa165aa82a98721a5621a5763a958b6a632aa460b2595a8400a2
  | 9 => 0x663aa495ab287aa630a3060b3021a7893aa493aa2a8ab010a1210a122a57
  | 10 => 0x087ba287ba2a1ba087a3287a32a7a8895ab0a3aa087aa160b3000a3121a7
  | 11 => 0x887b3363aa087b2121a36a3a3095a73a3a3487b3287b2063a3021a3295a7
  | 12 => 0x693aa5a8ab293aa510a152a57410a14a3aa487aa295ab400a3321a7360b3
  | 13 => 0x363a3487b2287b30a3a3495a7321a3695ab587aa063aa460b3421a7030a3
  | 14 => 0x687b3587b23a3aa421a3595a7463a3587ba5a1ba487ba587a35a7a8487a3
  | 15 => 0x687aa595ab6a3aa721a7760b3600a3887aa463aa095ab621a7430a3660b3
  | 16 => 0x887b2a32aa087b3895a7663a3621a38a8ab593aa093aa82a57610a1810a1
  | _ => 0x8a1ba687ba887ba8a7a8687a3887a3687b2587b3202aa695a7721a34a3a3

def path (t : Entry) (k : Nat) : Corner.Index :=
  ⟨((row (t.val/12) >>> (20*(t.val%12)+4*k))%16)%12,by omega⟩

def plan (t : Entry) (i : State) :=
  let j := image (path t 0) (label i)
  let k := image (path t 1) (fold j)
  let l := image (path t 2) (fold k)
  let m := image (path t 3) (fold l)
  let n := image (path t 4) (fold m)
  (fold n,score true j+score false k+score true l+score false m+score true n)

def entry (x : Fin 18) (y : Fin 12) : Entry := ⟨12*x.val+y.val,by omega⟩

theorem checked : ∀t i,plan t i=(label (get t i).1,(get t i).2.toNat) := by
  have h : ∀x y i,plan (entry x y) i=
      (label (get (entry x y) i).1,(get (entry x y) i).2.toNat) := by
    decide +kernel
  intro t i
  have a : entry ⟨t.val/12,by omega⟩ ⟨t.val%12,by omega⟩=t :=
    Fin.ext (by simp only [entry];omega)
  rw [←a]
  exact h _ _ i

def device (f : Rule) : Device :=
  let g := fun k a b=>path (pack (f a b)) k
  ((((stage true (g 0)).thenDo (stage false (g 1))).thenDo
    (stage true (g 2))).thenDo (stage false (g 3))).thenDo (stage true (g 4))

def word (f : Rule) := (device f).word

private theorem geometry (d : Device) {w t : Nat} (a : d.width=w) (b : d.time=t) :
    Corner.Size d.word w t := by
  rw [←a,←b]
  exact d.geometry

private theorem widths (u v : Device) :
    (u.thenDo v).width=u.width+v.width := rfl
private theorem times (u v : Device) :
    (u.thenDo v).time=u.time+v.time := rfl
private theorem spanOf (a : Bool) (p : Routing.Selector) :
    (stage a p).width=126048+Routing.spanOf a := rfl
private theorem timeOf (a : Bool) (p : Routing.Selector) :
    (stage a p).time=94320+Routing.timeOf a := rfl

theorem size (f : Rule) : Corner.Size (word f) 640785 479460 := by
  apply geometry (device f)
  · simp only [device,widths,spanOf,Routing.spanOf]
    decide
  simp only [device,times,timeOf,Routing.timeOf]
  decide

private theorem actionNext (u v : Device) (a b : Bool) (j : Label) :
    (u.thenDo v).next a b j=v.next a b (u.next a b j) := rfl
private theorem actionInc (u v : Device) (a b : Bool) (j : Label) :
    (u.thenDo v).inc a b j=u.inc a b j+v.inc a b (u.next a b j) := rfl
private theorem stageNext (active : Bool) (p : Routing.Selector) (a b : Bool) (j : Label) :
    (stage active p).next a b j=fold (image (p a b) j) := rfl
private theorem stageInc (active : Bool) (p : Routing.Selector) (a b : Bool) (j : Label) :
    (stage active p).inc a b j=score active (image (p a b) j) := rfl

theorem simulate (f : Rule) (a b : Bool) (i : State) :
    ((device f).next a b (label i),(device f).inc a b (label i))=plan (pack (f a b)) i := by
  simp only [device,actionNext,actionInc,stageNext,stageInc,plan]

theorem effect (f : Rule) (a b : Bool) (i : State) :
    Corner.Does (word f) a b (label i) (label (f a b i).1) (f a b i).2.toNat := by
  have e := (simulate f a b i).trans (checked (pack (f a b)) i)
  rw [decode] at e
  have d := (device f).action a b (label i)
  exact ⟨d.1.trans (Prod.mk.inj e).1,d.2.trans (Prod.mk.inj e).2⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Transducer

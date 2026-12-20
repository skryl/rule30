import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderLoopLoomQuadCrossTable

/-!
An arbitrary sequence of functions on the two physical data bits.
One slot uses 240 Rule 30 ticks and advances 116 ray labels.
The needed finite west prefix has exactly 364 cells per slot.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad.Cross
open Commands (Op)
open Carrier (ray)
open Packet (Has)
open Plan.Packed (join)
set_option maxRecDepth 8200
set_option maxHeartbeats 3200000

abbrev Blocks := List Map4

def compile : Blocks → Stream → Stream
  | [],p => p
  | f::s,p => instruction f (compile s p)
def output : Blocks → Reg → Reg
  | [],r => r
  | f::s,r => output s (f r)
def Records (x : Row) (t : Nat) (j : Int) (s : Blocks) (r : Reg) :=
  ∀u v,s=u++v → read x (t+240*u.length) (j+116*↑u.length)=output u r

theorem delay (w : List Op) (a b : Nat) (h : a+b≤w.length) :
    Shape (fun p=>lower a (cat w (lower b p))) w.length (a+b) := by
  refine ⟨h,?_,?_⟩
  · intro p
    rw [skip_lower,skip_cat,←lower_add,Nat.add_comm]
  intro m p q g
  have l : Same (w.length-b+m) (cat w (lower b p)) (cat w (lower b q)) := by
    have z : ∀n p q,n≤w.length → Same n (cat w p) (cat w q) := by
      intro k u v e i d
      have a : Same 0 u v := fun _ h=>by omega
      exact a.cat w i (by omega)
    by_cases u : b≤m
    · have v := (g.lower (m:=m-b) (k:=b) (by omega)).cat w
      exact fun i d=>v i (by omega)
    exact z _ _ _ (by omega)
  exact l.lower (k:=a) (by omega)

theorem turnShape : Shape turn 64 17 := by
  have a : Shape stream 44 13 :=
    (delay path 3 7 (by decide)).compose (shapeEmit flip)
  have b : Shape release 20 4 :=
    (delay front 0 4 (by decide)).compose (delay back 0 0 (by decide))
  exact a.compose b

theorem instructionShape (f : Map4) : Shape (instruction f) 240 58 := by
  let k := lookup (key f)
  exact (shapeRoute (k%128)).compose
    ((shapeInput (cmd (k/128%8))).compose (turnShape.compose
      ((shapeRoute (k/1024%128)).compose ((shapeInput (cmd (k/131072%8))).compose
        (turnShape.compose (shapeRoute (k/1048576)))))))

theorem shape (s : Blocks) : Shape (compile s) (240*s.length) (58*s.length) := by
  induction s with
  | nil =>
    refine ⟨by simp,?_,?_⟩
    · intro p;funext i;simp [skip,compile,Loom.lower]
    intro m p q h
    simpa [compile]
  | cons f s ih =>
    rw [List.length_cons,show 240*(s.length+1)=240+240*s.length by omega,
      show 58*(s.length+1)=58+58*s.length by omega]
    exact (instructionShape f).compose ih

variable {x : Row} {t : Nat} {j : Int} {p : Stream} {r : Reg} {s : Blocks}

theorem program (g : Slot x t j (compile s p) r) :
    Slot x (t+240*s.length) (j+116*↑s.length) p (output s r) := by
  induction s generalizing t j r with
  | nil => simpa [compile,output] using g
  | cons f s ih =>
    rw [List.length_cons,output,
      show t+240*(s.length+1)=t+240+240*s.length by omega,
      show j+116*↑(s.length+1:Nat)=j+116+116*↑s.length by omega]
    exact ih (perform g)

theorem records (g : Slot x t j (compile s p) r) : Records x t j s r := by
  intro u v e
  have append : compile (u++v) p=compile u (compile v p) := by
    clear g e
    induction u with
    | nil => rfl
    | cons f u ih => rw [List.cons_append,compile,compile,ih]
  rw [e,append] at g
  exact (program g).readout

def finite (s : Blocks) (r : Reg) : Row := fun i=>
  if -(364*(s.length:Int))<i then plant (compile s (fun _=>zero)) r i else false

theorem finiteRun (s : Blocks) (r : Reg) : Records (finite s r) 0 0 s r := by
  let p := compile s (fun _=>zero)
  have g := records (s:=s) (initial p r)
  intro u v e
  have l : u.length≤s.length := by rw [e,List.length_append];omega
  have h (j : Int) (d : 1≤j) : ray (finite s r) (0+240*u.length) (0+116*↑u.length+j)=
      ray (plant p r) (0+240*u.length) (0+116*↑u.length+j) :=
    light_cone (fun k z _=>if_pos (by omega))
  rw [read,h 8 (by decide),h 16 (by decide)]
  exact g u v e

theorem bounded (s : Blocks) (r : Reg) :
    Pulse.Blank (finite s r) 16 ∧
    (∀i,i≤ -(364*(s.length:Int)) → finite s r i=false) ∧
    (∀v i,i≠8 → i≠10 → i≠16 → finite s r i=finite s v i) := by
  refine ⟨?_,fun i a=>if_neg (by omega),?_⟩
  · intro i a
    rw [finite,if_pos (by omega)]
    exact (literal _ _).2.2.2.2 i a
  intro v i a b c
  simp [finite,plant,a,b,c]

theorem answer (s : Blocks) (r : Reg) :
    let x := finite s r
    let i := -(124*(s.length:Int))
    let z := output s r
    Rule30.run x (240*s.length) (i+8)=z.lo ∧
    Rule30.run x (240*s.length) (i+16)=z.hi := by
  have g := finiteRun s r s [] (by simp)
  rw [read,ray,ray,Int.zero_add,Nat.zero_add,
    show 116*↑s.length+8-↑(240*s.length:Nat)= -(124*(s.length:Int))+8 by omega,
    show 116*↑s.length+16-↑(240*s.length:Nat)= -(124*(s.length:Int))+16 by omega] at g
  exact ⟨congrArg Reg.lo g,congrArg Reg.hi g⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad.Cross

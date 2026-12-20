import Rule30.TrackSpoolSpindleAxleDialMemory

/-!
The literal, all repeated writes, the persistent edited trajectory and
the all-time readout share one installed row. Each operand occupies a
disjoint interval of 362 sites on the input.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial
open Ruler (frame)
open Bank (Entry Opcode eval Boot)
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500

def offset (T m n : Nat) := target T m+Station.point (endAt T m) n
def layout (x : Row) (T : Nat) (w : List Entry) (n : Nat) :=
  view (receiver x T w n) (-offset T w.length n)
def atRecord (T i : Nat) := line (register T) i
def slot (T i : Nat) := place (atRecord T i)
def dateAt (T i : Nat) := beginAt T+span i

variable {x : Row} {T n L : Nat} {j : Int} {b : Bool} {p w : List Entry} {e : Entry}

theorem east (x : Row) (T : Nat) (w : List Entry) (n : Nat) :
    Agree (layout x T w n) (plant x T w) (target T w.length) := by
  intro j l
  have z := (ordered T w.length).2.1
  rw [layout,view,receiver,Station.instrument,Station.close,
    if_neg (by unfold offset Station.point;omega),Station.seat,view,view,offset]
  congr 1
  omega

theorem oneSlot (j i : Int) (u v : Program) (d f : Bool)
    (lo : i<j) (h : i<j-↑(cells u)-362 ∨ j-↑(cells u)≤i) :
    initial j (u++.slot true d::v) i=initial j (u++.slot true f::v) i := by
  induction u generalizing j with
  | nil =>
    rw [cells] at h
    simp only [List.nil_append,initial,show ∀a,size (.slot true a)=362 from fun _=>rfl]
    split
    · rfl
    omega
  | cons a u ih =>
    rw [cells] at h
    simp only [List.cons_append,initial]
    split
    · exact ih _ (by omega) (by omega)
    rfl

theorem localData (x : Row) (T : Nat) (p w : List Entry) (f : Opcode) (b c : Bool)
    (j : Int) (l : j<slot T p.length ∨ slot T p.length+362≤j) :
    plant x T (p++(f,b)::w) j=plant x T (p++(f,c)::w) j := by
  let h := lead++code p++firstOps f
  let k := lastOps f++code w++exit
  have sc (d : Bool) : script (p++(f,d)::w)=h++(.slot true d::k) := by
    simp only [script,code,List.flatMap_append,List.flatMap_cons,command,h,k,
      List.append_assoc,List.cons_append]
  have g : cells h=652+width p.length+978 := by
    rw [show h=lead++code p++firstOps f by rfl,(plus _ _ 0).1,(plus _ _ 0).1,cost,(table f).1]
    rfl
  rw [plant,plant]
  split
  · rw [sc b,sc c]
    apply oneSlot _ _ _ _ _ _ (by assumption)
    rw [g]
    unfold slot place atRecord line register Bank.register Bank.start at l
    unfold port
    omega
  rfl

theorem isolated (x : Row) (T n : Nat) (p w : List Entry) (f : Opcode) (b c : Bool)
    (j : Int) :
    let m := p.length+(w.length+1)
    let s := slot T p.length-offset T m n
    j<s ∨ s+362≤j →
      receiver x T (p++(f,b)::w) n j=receiver x T (p++(f,c)::w) n j := by
  dsimp only
  intro a
  simp only [receiver,Station.instrument,Station.close,List.length_append,List.length_cons]
  split
  · rfl
  rw [Station.seat,Station.seat,view,view,view,view]
  apply localData
  unfold offset at a
  omega

theorem literalData (h : Tape x j (script (p++e::w))) :
    x (datum (line (Bank.start j) p.length))=e.2 := by
  rw [script,code,List.flatMap_append,←code,←code,List.append_assoc] at h
  have z := cut (code p) (cut lead h)
  rw [cost,show cells lead=652 by rfl] at z
  exact literal z

theorem shownAt (x : Row) (T n : Nat) (p : List Entry) (e : Entry) (w : List Entry) :
    layout x T (p++e::w) n (datum (atRecord T p.length))=e.2 := by
  have a : target T (p++e::w).length≤datum (atRecord T p.length) := by
    unfold datum place site atRecord target Bank.stop line width
    rw [List.length_append,List.length_cons]
    omega
  exact (east x T _ n _ a).trans (literalData (p:=p) (e:=e) (w:=w) (installed _ _ _))

theorem cleanEpoch (h : Boot x T L b) (w : List Entry) (n i : Nat) :
    Pulse.Blank (frame (layout x T w n) (dateAt T i)) L := by
  have v := ordered T w.length
  intro j l
  rw [(east x T w n).front _ _ (by omega)]
  exact blank h w _ (by unfold dateAt;omega) j l

theorem every (h : Boot x T L b) (w : List Entry) (n : Nat) :
    Repeats (frame (layout x T w n) (beginAt T)) (register T) L b w :=
  (loaded h w).repeats ((east x T w n).front _) (cleanEpoch h w n 0)

theorem memory (h : Boot x T L b) (n : Nat) (p : List Entry) (e : Entry) (w : List Entry) :
    Retained (frame (layout x T (p++e::w) n) (dateAt T p.length))
      (atRecord T p.length) L (eval p b) e w := by
  let u := p++e::w
  have a := State.prefixRun (p:=p) (r:=e::w) (loaded h u)
  rw [←Ruler.add] at a
  apply retain a _ (cleanEpoch h u n p.length) (by
    have v := (ordered T 0).2.2.2;unfold line;omega)
  have e : lower (line (register T) p.length) (e::w)=target T u.length := by
    unfold target lower Bank.stop line width u
    rw [List.length_append]
    omega
  rw [e]
  exact (east x T u n).front _

end Rule30.TrackSpool.Spindle.Axle.Dial

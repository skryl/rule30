import Rule30.CompassGrowthCounterTableLoop

/-!
One finite patch between two blank tails. The source word includes
the initial label and both natural register values. Only this initial
configuration is used by the compiler.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table
open Ruler (frame)
open Four.Signed (digits)
open Pulse (Word)
open Scale.Fresh (Ready)

variable {k : Nat}

def input (c : State k) : Word :=
  Pulse.pack (digits c.pc.val) (Growth.input c.x c.y)

def parse (k : Nat) (a : Word) : State k :=
  let (q,b) := Pulse.parse a
  let (x,y) := Growth.operands b
  ⟨⟨Watched.pack q%(k+1),Nat.mod_lt _ (Nat.succ_pos _)⟩,x,y⟩

theorem parsed (c : State k) : parse k (input c)=c := by
  simp [parse,input,Growth.operands,Growth.input,Pulse.parsed,Tally.digits_eq,
    Nat.mod_eq_of_lt c.pc.isLt]

def patch (u : Window) :=
  List.ofFn fun i : Fin (u.bound+1) => u.data (-(u.bound:Int)+↑i.val)

def encode (f : State k → Window) : Encoding where
  left := Watched.code.right
  right := Watched.code.right
  start a := -↑(f (parse k a)).bound
  data a := patch (f (parse k a))

theorem assembled (f : State k → Window) (c : State k)
    (g : Ready (f c).data (-↑(f c).bound)) :
    (encode f).row (input c)=(f c).data := by
  funext i
  rw [Encoding.row]
  simp only [encode,parsed]
  split
  · rw [g.edge.2 _ (by assumption)]
    simp [Watched.code,Period.read]
  dsimp only
  split
  · simp only [patch,parsed,List.get_eq_getElem,List.getElem_ofFn]
    rw [show -↑(f c).bound+↑(i- -↑(f c).bound).toNat=i by omega]
  rename_i h
  simp only [patch,List.length_ofFn] at h
  rw [g.high _ (by omega)]
  simp [Watched.code,Period.read]

variable (p : Program k) (c : State k)

def initial := launch p Rule30.Counter.one 0 c
def code := encode (initial p)

theorem installed : Holds p c (initial p c) :=
  placed p (w:=0) Scale.Fresh.single c

theorem prepare : (code p).row (input c)=(initial p c).data :=
  assembled (initial p) c (ready p (w:=0) Scale.Fresh.single c)

theorem loop (n : Nat) :
    let u := initial p c
    let v := state p u n
    let z := post v
    let d := source p c n
    z.data=frame ((code p).row (input c)) (elapsed p u n+1) ∧
      read p v=d ∧ report p z=d ∧ bit p z=expected p d ∧
      (alarm p z=true ↔ Two.stopped p d) ∧
      relay p z=source p c (n+1) ∧
      0<cost p v ∧ elapsed p u n+cost p v=elapsed p u (n+1) := by
  rw [prepare]
  exact (installed p c).observe n

theorem equivalent :
    Halts (Two.step p) (Two.stopped p) c ↔
      ∃ n, alarm p (post (state p (initial p c) n))=true :=
  (installed p c).equivalent

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table

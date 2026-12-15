import Rule30.TwoExpandEcho
import Rule30.ReturnProgram

/-! Composable Rule 30 return paths for the growing counter.
Only the path is installed in the western tape. The carried bit
and all higher material beyond the incoming register are free. -/
namespace Rule30.Two.Expand.Road
open Motion ReturnMemory Reflect
open Echo (Speed)
variable {x : Row} {j : Int} {b : Bool} {y : Tape} {k n : Nat}

inductive Leg where
  | bend (gate : Gate) (outward : Nat)
  | glide
  | hop

def Leg.time : Leg → Nat
  | .bend g k => g.script.length+(10*k+20)
  | .glide => 10
  | .hop => 14

def Leg.shift : Leg → Int
  | .bend _ k => (k:Int)-15
  | .glide | .hop => -6

def Leg.act : Leg → Bool → Bool
  | .bend g _ => g.result
  | .glide => id
  | .hop => Bool.not

def Leg.load : Leg → Tape → Tape
  | .bend g k,y => g.load (route y k 0)
  | .glide,y => FastReturn.rail y 1
  | .hop,y => carry y

theorem leg {c : Leg} (e : Live x j b (c.load y)) :
    Live (Rule30.run x c.time) (j+c.shift) (c.act b) y := by
  obtain ⟨p,h⟩ := e
  cases c with
  | bend g k =>
    have z := Reflect.turn (g:=g) (y:=route y k 0) h p
    have a : Travel (Rule30.run x g.script.length) (j-7) (g.send b) y k 0 := ⟨z.1,z.2⟩
    obtain ⟨u,v⟩ := a.returning
    rw [Leg.time,run_add,Leg.shift,show j+(↑k-15)=j-7+↑k-8 by omega]
    exact ⟨u,v⟩
  | glide =>
    obtain ⟨u,v⟩ := FastReturn.next (m:=0) (y:=y) h p
    rw [Leg.shift,show j+ -6=j-6 by omega]
    exact ⟨u,v⟩
  | hop =>
    obtain ⟨u,v⟩ := h.left p
    rw [Leg.shift,show j+ -6=j-6 by omega]
    exact ⟨u,v⟩

abbrev Path := List Leg

def time : Path → Nat
  | [] => 0
  | c::p => c.time+time p

def delta : Path → Int
  | [] => 0
  | c::p => c.shift+delta p

def act : Path → Bool → Bool
  | [],b => b
  | c::p,b => act p (c.act b)

def load : Path → Tape → Tape
  | [],y => y
  | c::p,y => c.load (load p y)

theorem execute {p : Path} (e : Live x j b (load p y)) :
    Live (Rule30.run x (time p)) (j+delta p) (act p b) y := by
  induction p generalizing x b j with
  | nil => simpa [time,delta,act,load,Rule30.run] using e
  | cons c p ih =>
    rw [time,delta,act,run_add,←Int.add_assoc]
    exact ih (leg (c:=c) e)

/-- Counts of holds, inverters, outward steps, glides and hops. -/
def path (h i k g f : Nat) : Path :=
  .bend (if h=0 then .test true else .hold) k ::
    (List.replicate (h-1) (.bend .hold 0) ++
     List.replicate (if h=0 then i-1 else i) (.bend (.test true) 0) ++
     List.replicate g .glide ++ List.replicate f .hop)

end Rule30.Two.Expand.Road

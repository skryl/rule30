import Rule30.DoubleRelayRestoreEdit

/-!
A five-tick bridge passes the raw zero signal of the restored X bank to
the signed Y router. Changing just the X decision bit reroutes Y as well.
-/
namespace Rule30.Two.SignedRelay.Restore
open Routing Routing.Op Packet

def bridge : Op := ⟨5,8,182,4⟩
def cross (x : Row) : Row := fun i => run x 5 (i-3)
def turn (x : Row) := route (cross x)
def reverse (x : Row) := Recurrent.toggle x 3

theorem bridgeSafe : bridge.Safe := by constructor <;> decide +kernel

private theorem table (q : Bool) :
    agree 6 (evolve (Plan.Packed.join 1 8 182 (code q)) 5) (sense q).code=true ∧
    agree 6 (evolve (Plan.Packed.join 1 8 182 (code q ^^^ (1 <<< 3))) 5)
      (sense (!q)).code=true := by
  cases q <;> decide +kernel

private theorem aligned (x : Row) : bridge.turn x=cross x := by
  funext i
  change run x 5 (i+5-8)=run x 5 (i-3)
  congr 1;omega

variable {x y : Row} {a k b l i : Nat} {q : Bool} {r : Branch} {z : Trace} {e : Cut}

theorem pass (p : LeftEq x (bridge.load y)) (v : Signal x q) :
    (LeftEq (cross x) y ∧ SignedRelay.Signal (cross x) (sense q)) ∧
    (LeftEq (cross (reverse x)) y ∧ SignedRelay.Signal (cross (reverse x)) (sense (!q))) := by
  have g : LeftEq (reverse x) (bridge.load y) := by
    intro j hj
    rw [reverse,Recurrent.toggle,if_neg (by omega),p _ hj]
  obtain ⟨u,w⟩ := readied bridgeSafe p
  obtain ⟨f,s⟩ := readied bridgeSafe g
  rw [aligned] at w s
  have t := ((show Has x (-8) 8 182 from u).append v).after (m:=6) 5 (by decide)
  have d : Has (reverse x) 0 10 (code q ^^^ (1 <<< 3)) := Recurrent.changed v 3
  have h := ((show Has (reverse x) (-8) 8 182 from f).append d).after (m:=6) 5 (by decide)
  refine ⟨⟨w,?_⟩,s,?_⟩
  · intro j hj
    rw [cross,show (0:Int)+j-3= -8+↑(5:Nat)+j by omega]
    exact t.replace (m:=6) (by decide) (table q).1 _ hj
  intro j hj
  rw [cross,show (0:Int)+j-3= -8+↑(5:Nat)+j by omega]
  exact h.replace (m:=6) (by decide) (table q).2 _ hj

def controller (r : Branch) (b l : Nat) (y : Row) :=
  bridge.load (r.op.load (bank b l y))

def start (r : Branch) (a k b l : Nat) (y : Row) : Row := fun j =>
  if j<0 then tape a k (controller r b l y) j
  else if j<10 then (code true).testBit j.toNat else false

theorem loaded (r : Branch) (a k b l : Nat) (y : Row) :
    Armed (start r a k b l y) a k (controller r b l y) true := by
  refine ⟨fun j hj => if_pos hj,?_⟩
  intro j hj
  rw [start,if_neg (by omega),if_pos (by omega),Int.zero_add,show (j:Int).toNat=j by omega]

structure Coupled (z : Trace) (r : Branch) (a k b l : Nat) (y : Row) : Prop where
  xBank : Done z a k (controller r b l y) true
  zero : terminal z k 3=decide (a=0)
  yBank : response (turn (terminal z k)) l b (r.choose (decide (a=0))) y
  other : response (turn (reverse (terminal z k))) l b (r.choose (!decide (a=0))) y

theorem Done.couple (v : Done z a k (controller r b l y) true) (fb : b+1<2^l) :
    Coupled z r a k b l y := by
  obtain ⟨⟨p,s⟩,u,w⟩ := pass (y:=r.op.load (bank b l y)) v.base v.packet
  have f : flag true a=decide (a=0) := by simp [flag]
  rw [f] at s w
  have h : SignedRelay.Armed (turn (terminal z k)) b l y (r.choose (decide (a=0))) :=
    (branch p s).2.2.1
  have g : SignedRelay.Armed (turn (reverse (terminal z k))) b l y
      (r.choose (!decide (a=0))) := (branch u w).2.2.1
  exact ⟨v,v.packet.raw.trans f,h.natural (by omega) (fun _ => fb),g.natural (by omega) (fun _ => fb)⟩

theorem machine (r : Branch) (y : Row) (fa : a<2^k) (fb : b+1<2^l) :
    let z := run (start r a k b l y)
    amount z 0 k=a ∧ amount z 2 k=amount z 4 k ∧ amount z 3 k=a ∧ Coupled z r a k b l y := by
  obtain ⟨o,u,w,h⟩ := (loaded r a k b l y).run fa
  exact ⟨o,u,w,h.couple fb⟩

theorem modified (r : Branch) (y : Row) (fa : a<2^k) (fb : b+1<2^l)
    (j : i<k) (move : e.change=true) (ok : e=.restored → 2^i ∣ a) :
    Coupled (edited (start r a k b l y) i e) r (a ^^^ 2^i) k b l y :=
  ((loaded r a k b l y).modified fa j move (fun h => ⟨rfl,ok h⟩)).couple fb

end Rule30.Two.SignedRelay.Restore

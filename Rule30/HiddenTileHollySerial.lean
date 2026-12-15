import Rule30.HiddenTileHollySwitch

/-! An arbitrary finite stream of updates. The last return
dispatches the packet on an infinite clear stock field. -/
namespace Rule30.HiddenTile.Holly.Home.Serial

open Fir (view)
open Rotor.Front.Pair.Compass (bit stock)

abbrev Codebook := List Map
def tape : Codebook → Row
  | [] => Launch low
  | m::ms => turn m (tape ms)
def Loaded (x : Row) (ms : Codebook) (i : Value) := Packet x (tape ms) i
def mount (ms : Codebook) (i : Value) := pack (tape ms) i
def value (ms : Codebook) (i : Value) (k : Nat) := eval (ms.take k) i

variable {x : Row} {ms qs : Codebook} {m : Map} {i : Value} {k t : Nat}

theorem initial (ms : Codebook) (i : Value) : Loaded (mount ms i) ms i :=
  Holly.packed _ _

theorem Loaded.advance (g : Loaded x (m::ms) i) : Loaded (run x period) ms (m i) :=
  Home.returned (f:=m) (y:=tape ms) g

theorem Loaded.split (g : Loaded x (ms++qs) i) :
    Loaded (orbit x ms.length) qs (eval ms i) := by
  induction ms generalizing x i with
  | nil => exact g
  | cons h ms ih =>
    rw [List.cons_append] at g
    rw [orbit,List.length_cons,Nat.mul_succ,Nat.add_comm,run_add,eval]
    exact ih g.advance

theorem Loaded.after (g : Loaded x ms i) (l : k≤ms.length) :
    Loaded (orbit x k) (ms.drop k) (value ms i k) := by
  have z : Loaded x (ms.take k++ms.drop k) i := by rwa [List.take_append_drop]
  have p := z.split
  rw [List.length_take,Nat.min_eq_left l] at p
  exact p

theorem Loaded.stored (g : Loaded x ms i) (l : k≤ms.length) :
    let b := (value ms i k).val
    run x (period*k) 4=b.testBit 2 ∧ run x (period*k) 6=b.testBit 1 ∧
    run x (period*k) 7=b.testBit 0 := Packet.cells (g.after l)

theorem Loaded.trigger (g : Loaded x [] i) : Trigger (start x) (label i) :=
  launch (y:=low) g

theorem Loaded.last (g : Loaded x ms i) :
    Trigger (start (orbit x ms.length)) (label (eval ms i)) := by
  have z : Loaded x (ms++[]) i := by rwa [List.append_nil]
  exact z.split.trigger

theorem Loaded.blank (g : Loaded x ms i) : run x 902 sensor=false := by
  have z : ∃y,Packet x (Launch y) i := by
    cases ms with
    | nil => exact ⟨low,g⟩
    | cons m ms => exact ⟨arm 5752 (tail m (tape ms)),g⟩
  obtain ⟨y,h⟩ := z
  have a := (sent (y:=cold y) h).base
  have e : run (Recurrent.frame x 25) 577 (-700)=run (fun _ => false) 577 (-700) := by
    apply light_cone
    intro j l u
    rw [a _ (by omega),cold,if_neg (by omega)]
  have b (n : Nat) (j : Int) : run (fun _ => false) n j=false := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih => rw [run,step,ih,ih,ih];rfl
  rw [b] at e
  rw [show 902=13*25+577 by decide,resume]
  exact e

theorem Loaded.beat (g : Loaded x ms i) (u : Nat) (l : u≤52117 ∨ ms=[]) :
    run x (965+u) sensor=Home.beat (label i) u := by
  have b : run (start x) u (-60)=Home.beat (label i) u := by
    cases ms with
    | nil => exact g.trigger.beat u
    | cons m ms =>
      have c : Cycle x i m (tape ms) := g
      exact c.signal.free.hears (by cases l with
        | inl h => unfold rail;omega
        | inr h => contradiction)
  rw [start,Fir.view_run,view,←run_add] at b
  exact b

theorem Loaded.hears (g : Loaded x ms i) (l : k≤ms.length) (u : Nat)
    (b : u≤52117 ∨ k=ms.length) :
    run x (anchor k+u) sensor=Home.beat (label (value ms i k)) u := by
  have e := (g.after l).beat u (b.imp_right fun h => by rw [h,List.drop_length])
  rw [orbit,←run_add,←Nat.add_assoc] at e
  exact e

theorem Loaded.terminal (g : Loaded x ms i) (u : Nat) :
    run x (anchor ms.length+u) sensor=Home.beat (label (eval ms i)) u := by
  have q := g.last.beat u
  rw [start,Fir.view_run,view,orbit,←run_add,←run_add,←Nat.add_assoc] at q
  exact q

theorem Loaded.recovered (g : Loaded x ms i) (l : 326<t) :
    run x (anchor ms.length+t+101) sensor=run x (anchor ms.length+t) sensor := by
  rw [Nat.add_assoc,g.terminal,g.terminal,Home.beat,Home.beat,if_neg (by omega),if_neg (by omega),stock,stock]
  exact bit.same (by omega)

end Rule30.HiddenTile.Holly.Home.Serial

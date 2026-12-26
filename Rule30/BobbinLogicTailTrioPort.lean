import Rule30.BobbinLogicTailTrioHold

/-! A fixed pair of controls uses a field with a prescribed local
phase history on each of the two live digits. The field may be
unchanged, or deliver any compatible successor word. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold
open Action (rep)
open Drift (Sends convert realizes)
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

def quiet (i : Site) (k : Nat) := history i ++ rest k
def shell (u : Tape) := leftLink ++ u ++ rightLink

theorem frame {i : Site} {k : Nat} {u v : Tape} (h : i ≠ 2)
    (c : Sends (quiet i k) u (quiet i k) v) :
    Sends (pulse i ++ rest k) (shell u) (pulse i ++ rest k) v := by
  obtain ⟨a,b⟩ := connect i h
  have g := ((a.thenRun (Sends.empty (rest k))).join c).join (b.thenRun (Sends.empty _))
  rw [List.nil_append,List.append_nil] at g
  exact g

def front (d : Code) (k : Nat) (a : Site → Tape) :=
  left ++ select fun i => convert (fromChoice d i) (rest k) (rep unit (d i).add ++ a i)
def back (d : Code) (k : Nat) (b : Site → Tape) :=
  (select fun i => convert (rest k) (toChoice d i) (b i)) ++ right

theorem transfer (d : Code) (k : Nat) (a b : Site → Tape) {u v : Tape}
    (i : Site) (h : i ≠ 2) (l : (fromChoice d i).length = (rest k).length)
    (c : Sends (quiet i k) u (quiet i k) v) :
    Sends (signal d i) (front d k a ++ shell u ++ back d k b) (exit d i)
      (rep unit (d i).add ++ (a i ++ v ++ b i)) := by
  have u := (openGate i).thenRun (Sends.empty (final d i))
  rw [List.append_assoc] at u
  have g := (choose i fun j => convert (fromChoice d j) (rest k)
    (rep unit (d j).add ++ a j)).thenRun (realizes _ _ _ l)
  have v := (closeGate i).thenRun (Sends.empty (final d i ++ [0]))
  rw [List.append_assoc] at v
  have t := (choose i fun j => convert (rest k) (toChoice d j) (b j)).thenRun
    (realizes _ _ _ (l.symm.trans (fits d i)))
  rw [toChoice,List.append_assoc (sink i)] at t
  have z := ((u.join g).join (frame h c)).join (t.join v)
  rw [List.nil_append,List.append_nil,List.append_assoc (rep _ _),List.append_assoc (rep _ _)] at z
  rw [exit,List.append_assoc (entering i).tail]
  exact z

theorem perform (d : Code) (u v : Tape) (i : Site)
    (h : Sends (signal d i) u (exit d i) (rep unit (d i).add ++ v)) (n : Nat) :
    turns (board u (5*n+digit i)) (duration d)=board v (Factor.eval (d i) n) := by
  have g := (scaled d i n).join h
  have q : 0::(entering i).tail=entering i := by
    clear g h
    decide +revert
  have e : 0::exit d i=input d i++[0] := by
    rw [exit,input,←List.cons_append,←List.cons_append,q]
  have z := Scale.closes (p:=0) (q:=0) (i:=input d i)
    (a:=(board u (5*n+digit i)).ones)
    ((congrArg (List.cons 0) g.1).trans e)
  rw [timing] at z
  rw [Factor.eval,board,board,rep.add unit (Factor.value (d i).scale*n),List.append_assoc]
  exact z.trans (congrArg (fun s => (⟨0,s⟩ : State)) g.2)

theorem pass (d : Code) (k : Nat) (a b : Site → Tape) {u v : Tape}
    (i : Site) (h : i ≠ 2) (l : (fromChoice d i).length = (rest k).length)
    (c : Sends (quiet i k) u (quiet i k) v) (n : Nat) :
    turns (board (front d k a ++ shell u ++ back d k b) (5*n+digit i)) (duration d) =
      board (a i ++ v ++ b i) (Factor.eval (d i) n) :=
  perform d _ _ i (transfer d k a b i h l c) n

theorem call (d : Code) (k : Nat) (a b : Site → Tape) (w : List Bool)
    (i : Site) (h : i ≠ 2) (l : (fromChoice d i).length = (rest k).length) (n : Nat) :
    turns (board (front d k a ++ field w ++ back d k b) (5*n+digit i)) (duration d) =
      board (a i ++ w.map code ++ b i) (Factor.eval (d i) n) := by
  exact pass d k a b i h l (bank i k w) n

def table (i : Site) : Factor.Op :=
  if i=1 then ⟨⟨0,1,0⟩,3⟩ else ⟨⟨1,0,0⟩,1⟩

theorem live (a b : Site → Tape) (w : List Bool) (n : Nat) :
    let v := front table 46 a ++ field w ++ back table 46 b
    turns (board v (5*n+3)) 100 = board (a 0 ++ w.map code ++ b 0) (2*n+1) ∧
    turns (board v (5*n+1)) 100 = board (a 1 ++ w.map code ++ b 1) (3*n+3) := by
  have g := call table 46 a b w 0 (by decide) (by decide +kernel) n
  have f := call table 46 a b w 1 (by decide) (by decide +kernel) n
  have l : duration table = 100 := by decide +kernel
  rw [l,show digit 0=3 from rfl,show Factor.eval (table 0) n = 2*n+1 from rfl] at g
  rw [l,show digit 1=1 from rfl,show Factor.eval (table 1) n = 3*n+3 from rfl] at f
  exact ⟨g,f⟩

theorem binary (d : Code) (k : Nat) (a b : Site → Tape) (w : List Bool)
    (i : Site) (h : i ≠ 2) (l : (fromChoice d i).length = (rest k).length) (n : Nat) :
    let t := Trio.tape (front d k a ++ field w ++ back d k b) (5*n+digit i)
    read t (stamp t (duration d)) =
      board (a i ++ w.map code ++ b i) (Factor.eval (d i) n) := by
  dsimp only
  rw [Fifo.exact]
  have g (u : Tape) (x : Nat) : scan 0 (Trio.tape u x)=board u x := Energy.install _ _
  rw [g,call d k a b w i h l n]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold

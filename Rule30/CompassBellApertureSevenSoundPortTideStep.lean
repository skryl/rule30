import Rule30.CompassBellApertureSevenSoundPortTideSource

/-! Packet dynamics and FIFO waiting for the first generated flag. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Tide.Source
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Siren (Tape Cell plain)

variable (p : Plan.Target) (w : Word)

def start := CTS.initial (source p w).prog (key p)
def packet (j : Nat) (u : Tape) := Seal.state (source p w) (60*j) (render u)
def offset (i : Nat) := 60*p.prog.size+60*i

theorem boot : Siren.after (start p w) (offset p 0)=packet p w 0 (plain w) := by
  rw [offset,Nat.mul_zero,Nat.add_zero,←last]
  exact reset p w

def rest (b : Bool) := [false,b]++List.replicate 10 false

theorem quietOp (j : Nat) (b : Bool) (u : Tape) :
    Siren.after (packet p w j (some b::u)) 1=
      Seal.state (source p w) (60*j+1)
        (header false++(b::(rest b++render u))) :=
  Siren.zero ..

theorem ordinary (j : Nat) (b : Bool) (u : Tape) :
    Siren.after (packet p w j (some b::u)) 47=
      Seal.state (source p w) (60*j+47) (b::(rest b++render u)) := by
  rw [packet,render,block,word,List.append_assoc,before]
  rfl

theorem sent (j : Nat) (b : Bool) (u : Tape) :
    Siren.after (packet p w j (some b::u)) 48=
      Seal.state (source p w) (60*j+48) (rest b++render (u++Siren.active p j b)) := by
  rw [show 48=47+1 from rfl,Siren.add,ordinary,Siren.after,iterateSource,iterateSource,
    Seal.consume,emit,join,List.append_assoc]

theorem lit (j : Nat) (u : Tape) :
    Siren.after (packet p w j (none::u)) 1=
      Seal.state (source p w) (60*j+1) (header true++render u) :=
  Siren.zero ..

private theorem nothing (j k : Nat) (l : 2<k) (h : k<47) (v : Word) :
    CTS.next (Seal.state (source p w) (60*j+k) (true::v))=
      Seal.state (source p w) (60*j+k+1) v := by
  rw [Seal.consume,silent p w j k l h,List.append_nil]

private theorem twice (j : Nat) (u : Tape) :
    Siren.after (packet p w j (none::u)) 60=
      packet p w (j+1) (u++[none,none]) := by
  change Siren.after (Seal.state (source p w) (60*j)
    (false::true::true::false::false::true::true::false::false::true::true::false::false::false::false::true::true::false::false::true::true::false::false::true::true::(List.replicate 35 false++render u))) 60=_
  rw [show 60=25+35 from rfl,Siren.add]
  have g := show ∀x : CTS.Config (source p w).prog,Siren.after x 25=iterateSource CTS.next x 25
    from fun _=>rfl
  rw [g]
  rw [iterateSource,Siren.zero]
  rw [iterateSource,Seal.consume,secondary p w j 1 (by decide)]
  simp only [List.cons_append]
  rw [iterateSource,Seal.consume,secondary p w j 2 (by decide)]
  simp only [List.cons_append]
  rw [iterateSource,Siren.zero]
  rw [iterateSource,Siren.zero]
  rw [iterateSource,nothing p w j 5 (by decide) (by decide)]
  rw [iterateSource,nothing p w j 6 (by decide) (by decide)]
  rw [iterateSource,Siren.zero]
  rw [iterateSource,Siren.zero]
  rw [iterateSource,nothing p w j 9 (by decide) (by decide)]
  rw [iterateSource,nothing p w j 10 (by decide) (by decide)]
  rw [iterateSource,Siren.zero]
  rw [iterateSource,Siren.zero]
  rw [iterateSource,Siren.zero]
  rw [iterateSource,Siren.zero]
  rw [iterateSource,nothing p w j 15 (by decide) (by decide)]
  rw [iterateSource,nothing p w j 16 (by decide) (by decide)]
  rw [iterateSource,Siren.zero]
  rw [iterateSource,Siren.zero]
  rw [iterateSource,nothing p w j 19 (by decide) (by decide)]
  rw [iterateSource,nothing p w j 20 (by decide) (by decide)]
  rw [iterateSource,Siren.zero]
  rw [iterateSource,Siren.zero]
  rw [iterateSource,nothing p w j 23 (by decide) (by decide)]
  rw [iterateSource,nothing p w j 24 (by decide) (by decide)]
  rw [iterateSource,List.append_assoc,List.append_assoc,before,packet,join]
  simp only [Nat.add_assoc]
  rw [show 60*(j+1)=60*j+60 by omega]
  rfl

theorem cycle (j : Nat) (a : Cell) (u : Tape) :
    Siren.after (packet p w j (a::u)) 60=
      packet p w (j+1) (u++Siren.write p j a) := by
  cases a with
  | none => exact twice p w j u
  | some b =>
    rw [show 60=48+12 from rfl,Siren.add,sent,show 12=2+10 from rfl,Siren.add _ 2]
    have a : ∀x : CTS.Config (source p w).prog,Siren.after x 2=iterateSource CTS.next x 2 := fun _=>rfl
    rw [a,rest,List.append_assoc,List.cons_append,List.cons_append,List.nil_append,
      iterateSource,Siren.zero,iterateSource,Seal.consume,inactive p w j b,List.append_nil,
      iterateSource,before,packet,Siren.write,show 60*(j+1)=60*j+48+1+1+10 by omega]

theorem pass (j : Nat) (u v : Tape) :
    ∃ z,Siren.after (packet p w j (u++v)) (60*u.length)=
      packet p w (j+u.length) (v++z) := by
  induction u generalizing j v with
  | nil => exact ⟨[],by simp [Siren.after,iterateSource]⟩
  | cons a u ih =>
    rw [List.cons_append,List.length_cons,show 60*(u.length+1)=60+60*u.length by omega,
      Siren.add _ 60,cycle,List.append_assoc,show j+(u.length+1)=j+1+u.length by omega]
    obtain ⟨z,e⟩ := ih (j+1) (v++Siren.write p j a)
    exact ⟨Siren.write p j a++z,by rw [e,List.append_assoc]⟩

theorem unmarked (j : Nat) (b : Bool) (u : Word)
    (h : ¬p.marked (Seal.state p j (b::u))) :
    Siren.after (packet p w j (plain (b::u))) 60=
      packet p w (j+1) (plain (u++Bell.emit p j b)) := by
  change Siren.after (packet p w j (some b::plain u)) 60=_
  rw [cycle,Siren.write,Siren.safe h,plain,plain,plain,List.map_append]

theorem high (j : Nat) (u : Tape) :
    (Siren.after (packet p w j u) 1).tape.head?=some true ↔ ∃v,u=none::v := by
  cases u with
  | nil =>
    rw [Siren.freeze (by rfl)]
    simp [packet,Seal.state,render]
  | cons a u =>
    cases a with
    | none =>
      rw [lit]
      exact iff_of_true rfl ⟨_,rfl⟩
    | some b =>
      rw [quietOp]
      exact iff_of_false (by change ¬some false=some true;decide) (by simp)

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Tide.Source

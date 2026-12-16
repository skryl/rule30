import Rule30.PentaSlantRecord

/-! Every frame of both fields has a contact, in queue order.
The all-cell diagnostic swaps a bounded code for a record, not
the single edited symbol from the transmission test. -/
namespace Rule30.Penta.Slant
open HiddenTile
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Balance
set_option Elab.async false

def editRecord (z : Row) (j : Int) (x : Bool) (t : Nat) (c : Bool) (s : Nat) :=
  if s<t then run z s
  else run (replace (run z t) (j+↑t) (polarity x c) t) (s-t)

structure Route (z : Row) (w : Word) (j : Int) (i n : Nat) (x b : Bool) (t : Nat)
    (withBit : Bool → Row) : Prop extends Contact z w j i n x b t where
  fix : ∀c s,t≤s → editRecord z j x t c s=run (withBit c) s
  sound : ∀c,(∃ s,Balance.detector.fires (editRecord z j x t c s)) ↔
    Balance.detector.eventually (withBit c)

theorem route (k : Nat) (u : Word) (x b : Bool) (v : Word)
    (w : Word) (i n : Nat) (l : i<n) (d : (lead n).length≤u.length)
    (a : SourceAt w i (frame x b) (report x b)) :
    Route (slot k u (polarity x b) v) w (laneAt k u v) i n x b (release u)
      (fun c => slot k u (polarity x c) v) := by
  have z : release u<crossing u+48 := by unfold release;omega
  refine ⟨contact k u x b v w i n l d a,?_,?_⟩
  · intro c s e
    rw [editRecord,if_neg (by omega),←site,substitute _ _ _ _ _ _ z,←run_add,Nat.add_sub_of_le e]
  intro c
  exact (verdict k u (polarity x b) (polarity x c) v _ z).trans (Balance.correct _ _).symm

theorem fieldJoin (x : Bool) (p r : Word) (b : Bool) :
    field x (p++b::r)=field x p++(frame x b++field x r) := by
  rw [field,List.flatMap_append,List.flatMap_cons];rfl

theorem leftSlot (p : Word) (b : Bool) (s r : Word) :
    device (p++b::s) r=slot r.length
      (lead (p.length+1+s.length+r.length)++p) (polarity false b) (s++r.map (!·)) := by
  have e : (p++b::s).length=p.length+1+s.length := by simp;omega
  simp [device,bits,slot,e,List.append_assoc,polarity]

theorem rightSlot (l p : Word) (b : Bool) (s : Word) :
    device l (p++b::s)=slot (p.length+1+s.length)
      (lead (l.length+(p.length+1+s.length))++(l++p.map (!·))) (polarity true b) (s.map (!·)) := by
  have e : (p++b::s).length=p.length+1+s.length := by simp;omega
  simp [device,bits,slot,e,List.append_assoc,polarity]

theorem westField (p : Word) (b : Bool) (s r : Word) :
    let l := p++b::s
    let n := p.length+1+s.length+r.length
    let u := lead n++p
    Route (device l r) (input l r) (laneAt r.length u (s++r.map (!·))) p.length n
      false b (release u) (fun c => device (p++c::s) r) := by
  dsimp only
  have a := syntaxAt false b p.length (input (p++b::s) r)
    (field false p) (field false s++field true r) (width _ _) (by
      rw [input,fieldJoin];simp only [List.append_assoc])
  rw [leftSlot]
  simp only [leftSlot]
  exact route _ _ _ _ _ _ _ _ (by omega) (by rw [List.length_append];omega) a

theorem eastField (l p : Word) (b : Bool) (s : Word) :
    let r := p++b::s
    let n := l.length+(p.length+1+s.length)
    let u := lead n++(l++p.map (!·))
    Route (device l r) (input l r) (laneAt (p.length+1+s.length) u (s.map (!·))) (l.length+p.length) n
      true b (release u) (fun c => device l (p++c::s)) := by
  dsimp only
  have a := syntaxAt true b _ (input l (p++b::s))
    (input l p) (field true s) (size _ _) (by rw [input,input,fieldJoin,List.append_assoc])
  rw [rightSlot]
  simp only [rightSlot]
  exact route _ _ _ _ _ _ _ _ (by omega) (by rw [List.length_append];omega) a

end Rule30.Penta.Slant

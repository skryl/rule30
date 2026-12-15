import Rule30.CompassBellApertureSevenLink

/-!
The fixed 3384-phase cyclic tag source and the stationary Rule 30
receiver agree on the encoded family of starting tapes. One source
epoch may require many CTS bit steps. We compare complete epochs
and do not claim one Rule 30 transition per CTS bit.
-/
namespace Rule30.Watched.Control.Seven.Scan

variable {w : Tape} {x : Nat}

variable {k m d : Nat} {s : Line}

theorem Link.cycle (g : Link k m d x s) (u : accept x=false) :
    ∃ s', Progress 0 (board k m 0 s) 0 (board (k+7) (m+14) 0 s') ∧
      Link (k+7) (m+14) (d+7) (update x) s' := by
  have a := g.forward 0
  have b := a.forward 1
  have c := b.forward 2
  have e := c.forward 3
  have f := e.forward 4
  have h := f.forward 5
  have j := h.forward 6
  have l := g.step (t:=0) (fun _ => u)
  have l := l.trans (a.step (t:=1) (by intro;contradiction))
  have l := l.trans (b.step (t:=2) (by intro;contradiction))
  have l := l.trans (c.step (t:=3) (by intro;contradiction))
  have l := l.trans (e.step (t:=4) (by intro;contradiction))
  have l := l.trans (f.step (t:=5) (by intro;contradiction))
  have l := l.trans (h.step (t:=6) (by intro;contradiction))
  exact ⟨_,l,j⟩

theorem epoch (g : source 0 x w) (e : accept x=false) :
    ∃ w', Progress 0 w 0 w' ∧ source 0 (update x) w' := by
  obtain ⟨k,m,d,s,h,rfl⟩ := g
  obtain ⟨y,p,q⟩ := h.cycle e
  exact ⟨_,p,_,_,_,_,q,rfl⟩

theorem produces (g : source 0 x w) :
    chip.reach 0 w ↔ Halts update (fun z => accept z=true) x := by
  constructor
  · rintro ⟨n,a⟩
    induction n using Nat.strongRecOn generalizing w x with
    | ind n ih =>
      cases v : accept x with
      | true => exact ⟨0,v⟩
      | false =>
        obtain ⟨w',⟨m,l,b⟩,g'⟩ := epoch g v
        obtain ⟨k,u⟩ := b.shrink a
        obtain ⟨j,r⟩ := ih _ (by omega) g' u
        exact ⟨j+1,r⟩
  rintro ⟨n,a⟩
  induction n generalizing w x with
  | zero => exact exits g rfl a
  | succ n ih =>
    cases v : accept x with
    | true => exact exits g rfl v
    | false =>
      obtain ⟨_,u,g'⟩ := epoch g v
      exact u.push (ih g' a)

def startLine (b : List Bool) : Line := fun i =>
  binary ((value b).testBit i) (decide (i=0 ∨ i=12 ∨ i=13))

def size (b : List Bool) := b.length+16
def exponent (b : List Bool) := (size b).log2+1
def input (b : List Bool) := board (exponent b) (size b) 0 (startLine b)
def tape (b : List Bool) := chip.encode (input b)
def target := chip.target

theorem linked (b : List Bool) : Link (exponent b) (size b) 0 (value b) (startLine b) := by
  refine ⟨Nat.le_of_lt Nat.lt_log2_self,by unfold size;omega,?_,?_,?_⟩
  · intro i
    rw [Nat.zero_add,startLine,(read _ _).1]
  · intro i
    rw [startLine,(read _ _).2]
  · intro i l
    unfold size at l
    rw [startLine,(read _ _).1,value,pack_bit,List.getElem?_eq_none (by simp [mount];omega)]
    rfl

theorem ready (b : List Bool) : source 0 (value b) (input b) :=
  ⟨_,_,_,_,linked b,rfl⟩

theorem selects (b : List Bool) :
    Halts CTS.next target.marked (CTS.initial target.prog (tape b)) ↔
      Halts update (fun z => accept z=true) (value b) := by
  have h := produces (ready b)
  unfold Tag.Table.reach at h
  rw [chip.initial] at h
  exact h

theorem alarm_iff (b : List Bool) :
    alarm.eventually (code.row b) ↔
      Halts CTS.next target.marked (CTS.initial target.prog (tape b)) := by
  rw [every,selects]

end Rule30.Watched.Control.Seven.Scan

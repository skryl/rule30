import Rule30.MovingReelMarchEchoLoop

/-!
Both physical FIFO cells are zero at every stored pair after two
operations. The old tail is still present east of this working area.
-/
namespace Rule30.MovingReel.March.Echo
open Drive (Command)
open Center.Reverse (word)

abbrev Log := List (Nat × Segment)

def Seen (z : Row) (ws : Log) :=
  ∀i cut v,ws[i]?=some (cut,v) → Has (station z (i+1)) v

def check (ws : Log) (t k v : Nat) : Bool :=
  match ws[t-1]? with
  | none => false
  | some (_,x) => decide (k≤x.width) && x.value%2^k == v

def mark (ws : Log) (t : Nat) (v : Bool) : Bool :=
  match ws[t-1]? with
  | none => false
  | some (_,x) => decide (12<x.width) && x.value.testBit 12 == v

def wanted (b : Bool) (i : Nat) := if i=0 then b else false

def lead (b : Bool) (i : Nat) := if i=1 then b else false

def sample (ws : Log) (b : Bool) (j : Nat) :=
  let t := Fifo.slot j
  check ws t 24 (Fifo.pair (lead b j) (wanted b j)) &&
  check ws (t+1) 24 (Fifo.front (lead b j) (wanted b j)) &&
  mark ws (t+2) (wanted b j)

variable {cs : List Command} {ws vs : Log} {u y : Segment} {p z : Row} {again b : Bool}

theorem history (h : valid u y cs ws=true) (w : West z (route cs p)) (a : Has z u) :
    Seen z ws := by
  induction cs generalizing ws u z with
  | nil =>
    cases ws with
    | cons => contradiction
    | nil => intro i cut v l;simp at l
  | cons c cs ih =>
    cases ws with
    | nil => contradiction
    | cons e ws =>
      obtain ⟨m,x⟩ := e
      rw [valid,Bool.and_eq_true,Bool.and_eq_true] at h
      have g := applyStep (p:=route cs p) (c:=c) w
        (show word z 0 u.width=u.value from a) (of_decide_eq_true h.1.1) h.1.2
      intro i cut v l
      cases i with
      | zero =>
        simp at l
        rw [←l.2]
        exact g.2
      | succ i =>
        rw [List.getElem?_cons_succ] at l
        have f := ih h.2 g.1 g.2 i cut v l
        rw [compose,Nat.add_comm 1] at f
        exact f

theorem Seen.join (s : Seen z ws) (g : Seen (station z ws.length) vs) :
    Seen z (ws++vs) := by
  intro i cut v l
  by_cases d : i<ws.length
  · rw [List.getElem?_append_left d] at l
    exact s i cut v l
  rw [List.getElem?_append_right (by omega)] at l
  have a := g _ cut v l
  rw [compose,show ws.length+(i-ws.length+1)=i+1 by omega] at a
  exact a

theorem Seen.checked {i k v : Nat} (s : Seen z ws) (l : 0<i) (h : check ws i k v=true) :
    word (station z i) 0 k=v := by
  unfold check at h
  split at h
  · contradiction
  rename_i m x e
  rw [Bool.and_eq_true,beq_iff_eq] at h
  have f := s _ m x e
  rw [show i-1+1=i by omega] at f
  rw [←cropped _ _ _ _ (of_decide_eq_true h.1),show word (station z i) 0 x.width=x.value from f,h.2]

theorem Seen.marked {i : Nat} (s : Seen z ws) (l : 0<i) (h : mark ws i b=true) :
    Fifo.lane z i=b := by
  unfold mark at h
  split at h
  · contradiction
  rename_i m x e
  rw [Bool.and_eq_true,beq_iff_eq] at h
  have f := s _ m x e
  rw [show i-1+1=i by omega] at f
  have a := h.2
  rw [←show word (station z i) 0 x.width=x.value from f,Center.word_bit _ _ (of_decide_eq_true h.1),
    station,ForwardLoom.Braid.view] at a
  exact a

theorem observed (h : Ready z again b) : Seen z (beginLog again b++endLog b) := by
  have w : West z (route beginPart (route endPart (probe rail))) := by
    have e : West z (route commands (probe rail)) := fun j l=>(h.west j l).trans (fixed j l)
    rw [commands,route,List.foldr_append] at e
    exact e
  have g := sound (beginOK again b) w h.incomingData
  apply Seen.join (history (beginOK again b) w h.incomingData)
  rw [show (beginLog again b).length=beginPart.length by cases again <;> cases b <;> decide +kernel]
  exact history (endOK b) g.1 g.2

def Reading (z : Row) (b : Bool) (j : Nat) :=
  let t := Fifo.slot j
  word (station z t) 0 24=Fifo.pair (lead b j) (wanted b j) ∧
  word (station z (t+1)) 0 24=Fifo.front (lead b j) (wanted b j) ∧
  Fifo.lane z (t+2)=wanted b j

theorem Seen.reading (s : Seen z ws) {j : Nat} (e : sample ws b j=true) : Reading z b j := by
  unfold sample at e
  dsimp only at e
  rw [Bool.and_eq_true,Bool.and_eq_true] at e
  exact ⟨s.checked (by unfold Fifo.slot;omega) e.1.1,
    s.checked (by omega) e.1.2,s.marked (by omega) e.2⟩

set_option maxRecDepth 8000 in
theorem readings (h : Ready z again b) (j : Nat) (l : j<11) : Reading z b j := by
  have e : ∀i : Fin 11,sample (beginLog again b++endLog b) b i.val=true := by
    cases again <;> cases b <;> decide +kernel
  exact (observed h).reading (e ⟨j,l⟩)

end Rule30.MovingReel.March.Echo

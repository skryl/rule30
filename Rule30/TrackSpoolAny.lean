import Rule30.TrackSpoolTwin

/-! Three complete scheduled passes for every binary input word,
including odd and empty words. The observer knows the initial length.
That length determines the cursor tap and the choice between the
two Y scripts. No address depends on a letter value. -/
namespace Rule30.TrackSpool.Lanes
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Window
set_option Elab.async false
set_option maxRecDepth 5000

def raw (bs : Word) := Weave.start table (true,bs)
def phase (n : Nat) := decide (n%2=0)
def emitted (bs : Word) := (Track.thin bs.tail).flatMap (Track.emit payload)
def text (p v : Bool) (bs : Word) :=
  if v then Weave.middle (bs.flatMap (table.write p)) else Weave.input bs

theorem text_append (p v : Bool) (a b : Word) :
    text p v (a++b)=text p v a++text p v b := by
  cases v <;> simp only [text,Bool.false_eq_true,↓reduceIte,Weave.input,
    Weave.middle,List.flatMap_append]

theorem next (bs : Word) : Code.epoch (raw bs) 2=
    Weave.start table (phase bs.length,emitted bs) := by
  change Code.pass (Code.pass (Weave.start table (true,bs)))=_
  rw [Weave.first,Weave.second]
  change Weave.start table (Weave.turn machine.compile (true,bs))=_
  rw [Weave.Machine.exactly,machine,Track.substitute]
  rfl

theorem firstPass (bs : Word) (v : Bool) :
    Code.epoch (raw bs) (2*0+v.toNat)=(⟨Weave.slot true,text true v bs⟩ : Config) := by
  cases v
  · rfl
  exact Weave.first table (true,bs)

theorem secondPass (bs : Word) (v : Bool) :
    Code.epoch (raw bs) (2*1+v.toNat)=
      (⟨Weave.slot (phase bs.length),text (phase bs.length) v (emitted bs)⟩ : Config) := by
  cases v
  · exact next bs
  change Code.pass (Code.epoch (raw bs) 2)=_
  rw [next,Weave.first];rfl

def front (x : Row) (z : Int) (v : Bool) : Nat → Word
  | 0 => []
  | n+1 =>
    (sample x z 0 v).tape.drop (if v then 12 else 8) ++ front x (z+pitch) v n

/-- From each possible 48-bit script retain the first 12 positions
and the final 12. If the second script is absent the first 12 remain. -/
def narrow (w : Word) :=
  w.take 12 ++ ((w.drop 36).take 12 ++ ((w.drop 48).take 12 ++ (w.drop 84).take 12))
def select (p v : Bool) (w : Word) := if !p && v then narrow w else w

def back (x : Row) (z : Int) (p v : Bool) : Nat → Word
  | 0 | 1 => []
  | n+2 =>
    select p v (sample x (z+pitch) 1 v).tape ++ back x (z+pitch+pitch) p v n

theorem opened {x : Row} {z : Int} {bs : Word} (h : Ready x z bs) (v : Bool) :
    front x z v bs.length=text true v bs := by
  induction bs generalizing z with
  | nil => cases v <;> rfl
  | cons b bs ih =>
    have e : through (some b) (2*0+v.toNat) := by
      cases b <;> cases v <;> simp [through]
    rw [List.length_cons,front,ih (tailReady h),sampleLocal (head h) 0 v (by cases v <;> decide),
      show lane z b=Window.input z (some b) from rfl,orbit _ _ _ _ e,
      show b::bs=[b]++bs from rfl,text_append]
    cases b <;> cases v <;> rfl

theorem returned {x : Row} {z : Int} {bs : Word} (h : Ready x z bs) (p v : Bool) :
    back x z p v bs.length=text p v (emitted bs) := by
  induction bs using Track.thin.induct generalizing z with
  | case1 => cases v <;> rfl
  | case2 => cases v <;> rfl
  | case3 a b bs ih =>
    have e : through (some b) (2*1+v.toNat) := by
      cases b <;> cases v <;> simp [through]
    have out : emitted (a::b::bs)=Track.emit payload b++emitted bs := by
      cases bs <;> rfl
    rw [List.length_cons,List.length_cons,back,ih (tailReady (tailReady h)),
      sampleLocal (head (tailReady h)) 1 v (by cases v <;> decide),
      show lane (z+pitch) b=Window.input (z+pitch) (some b) from rfl,orbit _ _ _ _ e,
      out,text_append]
    cases b <;> cases p <;> cases v <;> rfl

def track (n k : Nat) := if k=0 then true else phase n
def tap (z : Int) (n k : Nat) (v : Bool) :=
  z+↑(ticks k v)+1000+if track n k then Window.phase v else 1

theorem cursor (bs : Word) (z : Int) (k : Nat) (v : Bool) (l : k≤1) :
    run (place z bs) (ticks k v) (tap z bs.length k v)=track bs.length k := by
  have h : agree (place z bs) (match bs with
      | [] => Pulse.base z
      | b::_ => lane z b) z 2750 := by
    cases bs with
    | nil => intro _ _ _;rfl
    | cons b bs => exact head (ready _ _)
  have g : ∀ i : Int,z+2<i → (match bs with
      | [] => Pulse.base z
      | b::_ => lane z b) i=Pulse.base z i := by
    intro i hi
    cases bs with
    | nil => rfl
    | cons b bs =>
      change Window.start z (frame (some b)) i=_
      rw [Window.start,if_neg (by omega),if_neg (by omega)]
  have m : ticks k v≤742 := by cases v <;> simp [ticks] <;> omega
  have d : z+↑(ticks k v)+1000≤tap z bs.length k v ∧
      tap z bs.length k v≤z+↑(ticks k v)+1004 := by
    unfold tap Window.phase
    split <;> first | omega | split <;> omega
  rw [cone h _ _ (by omega) (by omega),downstream g _ _ (by omega),Pulse.travel,Pulse.base,tap]
  cases track bs.length k <;> cases v <;>
    simp only [ticks,Window.phase,Bool.false_eq_true,↓reduceIte,decide_eq_true_eq,
      decide_eq_false_iff_not] <;> omega

def arbitrary (x : Row) (z : Int) (n k : Nat) (v : Bool) : Config :=
  ⟨Weave.slot (run x (ticks k v) (tap z n k v)),
    if k=0 then front x z v n else back x z (phase n) v n⟩

theorem words (bs : Word) (z : Int) (k : Nat) (v : Bool) (l : k≤1) :
    arbitrary (place z bs) z bs.length k v=
      iterateSource CTS.next (raw bs) (Code.elapsed (raw bs) (2*k+v.toNat)) := by
  rw [arbitrary,cursor _ _ _ _ l,Code.source]
  rcases show k=0 ∨ k=1 by omega with rfl|rfl
  · rw [if_pos rfl,opened (ready _ _),firstPass];rfl
  rw [if_neg (show (1:Nat)≠0 by decide),returned (ready _ _),secondPass];rfl

end Rule30.TrackSpool.Lanes

import Rule30.ForwardLoomMirrorResult

/-! Read a real incoming bit once, then compare every pair of
copied signs. Only a one and a tie together give the early pulse. -/
namespace Rule30.ForwardLoom.Sieve.Gate
open HiddenTile
open Weave
open Mirror (Test)
open Ruler (frame)

def menu : Oak.Menu := fun _ => ⟨true,false⟩
def west := Elm.base menu 0 0
def width (q : Nat) := 5178+10305*q
def phase (q : Nat) := 130+236*q
def duration (q : Nat) := 4666+7924*q
def start (q : Nat) : Int := -↑(duration q)+↑(width q)
def pin (q : Nat) := start q+957
def line (vs : List Test) := triple false ++ Mirror.blocks vs
def value (vs : List Test) (b : Bool) := b && !Mirror.high vs

def panel (x : Row) (vs : List Test) : Row := fun i =>
  let t := duration vs.length
  if i < -↑t then Mirror.rewind west (phase vs.length) t (-↑t-1-i).toNat
  else place x (start vs.length) (line vs) i

theorem sizes (vs : List Test) :
    start vs.length-↑(Weave.width (line vs))= -↑(duration vs.length) ∧
    17+offset (line vs)=phase vs.length := by
  rw [start,width,line,width_add,offset_add,(triple_size _).1,(triple_size _).2,
    (Mirror.layout vs).1,(Mirror.layout vs).2,phase]
  omega

theorem bound (q : Nat) : 0<pin q := by unfold pin start duration width;omega

theorem timing (vs : List Test) (b : Bool) :
    Weave.duration (line vs) b=4666+7890*vs.length+34*(Mirror.count vs+(!b).toNat) := by
  have h : state (triple false) b=b ∧
      time (triple false) b=2969+34*(!b).toNat := by cases b <;> decide
  have g := (Mirror.norm vs b).2
  unfold Weave.duration at g
  rw [Weave.duration,line,time_add,h.1,h.2]
  omega

theorem above (x : Row) (vs : List Test) {i : Int} (l : pin vs.length≤i) :
    panel x vs i=x i := by
  have z := bound vs.length
  rw [panel,if_neg (by omega),upper _ _ _ l]

theorem lower (x y : Row) (vs : List Test) {i : Int} (l : i<pin vs.length) :
    panel x vs i=panel y vs i := by
  rw [panel,panel,separate x y _ _ l]

def Ready (x : Row) (vs : List Test) := ∀ i,pin vs.length>i → x i=panel x vs i

theorem loaded (x : Row) (vs : List Test) : Ready (panel x vs) vs :=
  fun _ h => lower _ _ _ h

variable {x : Row} {vs : List Test}

theorem Ready.weave (g : Ready x vs) : Loaded x (start vs.length) (line vs) := by
  have z := Weave.loaded x (start vs.length) (line vs)
  have e := (sizes vs).1
  constructor
  · apply Scale.congruent z.1
    intro i hi l
    rw [g i (by unfold pin;omega),panel,if_neg (by omega)]
  intro i hi
  rw [g _ (by unfold pin;omega),panel,if_neg (by omega),z.2 _ hi]

theorem Ready.soon (g : Ready x vs) (h : vs.length≤Mirror.count vs)
    {t : Nat} (l : t<duration vs.length) :
    Strip (frame x t) (-↑(duration vs.length)) 2 (pair (phase vs.length+t)) := by
  rw [←(sizes vs).1,←(sizes vs).2]
  apply g.weave.idle rfl
  rw [timing]
  unfold duration at l
  omega

theorem Ready.read (g : Ready x vs) (h : vs.length≤Mirror.count vs) :
    run x (duration vs.length) 0=(!value vs (x (pin vs.length))) := by
  have z := g.weave.first (s:=x (pin vs.length)) rfl
  rw [timing,(sizes vs).1,(sizes vs).2] at z
  have e (t : Nat) : frame x t (-↑t)=run x t 0 := by rw [frame,show -(t:Int)+t=0 by omega]
  rw [←e]
  by_cases c : value vs (x (pin vs.length))=true
  · rw [c]
    simp only [value,Mirror.high,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not] at c
    have u := z.2.1
    rw [c.1,show 4666+7890*vs.length+34*(Mirror.count vs+(!true).toNat)=duration vs.length by
      rw [show (!true).toNat=0 from rfl];unfold duration;omega] at u
    exact u
  have r : duration vs.length<4666+7890*vs.length+
      34*(Mirror.count vs+(!x (pin vs.length)).toNat) := by
    simp only [value,Mirror.high,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not] at c
    cases f : x (pin vs.length) <;> simp [f,duration] at * <;> omega
  rw [Bool.eq_false_iff.mpr c,z.1 _ r,pair,
    show (phase vs.length+duration vs.length)%34=2 by unfold phase duration;omega]
  exact (live false).2

end Rule30.ForwardLoom.Sieve.Gate

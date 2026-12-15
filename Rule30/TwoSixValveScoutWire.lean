import Rule30.TwoSixValveScoutAccept

/-!
Use the sites returned by the live search to drive every write
comparison and to latch the next three phases. The mapped line
emits the very same bits as a line supplied the abstract rays.
-/
namespace Rule30.Two.Six.Valve.Scout
open Ray.Field (Board Calibrated)
open Pipe (Port Bits)

def taps (s : Board) (z : Line) (t j : Nat) := Pipe.live s (z.sites j) t

def line (s : Board) (z : Line) (u : Port) (b d : Nat) : Nat → Bits u.width
  | 0 => fun _ => false
  | n+1 => Pipe.tick (Pipe.cut u.width u.phase) (line s z u b d n) (taps s z (b+n)) d

def hit (s : Board) (z : Line) (u : Port) (b d n : Nat) :=
  if h : u.width-1<u.width then line s z u b d n ⟨u.width-1,h⟩ else false

def join (s : Board) (z : Line) (u : Port) (t : Nat) : Port :=
  ⟨u.width+3,fun j => if j<u.width then u.phase j else
    if j<u.width+3 then taps s z (t+(j-u.width)) j else false,t+3⟩

def Move (s : Board) (u : Port) (lag d : Nat) (v : Port) :=
  ∃ z, Found s (u.width+6) z ∧
    let b := max (u.now+lag) z.now
    ∃ n, hit s z u b d n=true ∧ (∀ k<n, hit s z u b d k=false) ∧ v=join s z u (b+n)

variable {s : Board} {z : Line} {u v r : Port} {lag d b i : Nat}

theorem Found.signal (f : Found s i z) (h : Calibrated s) (t j : Nat) (l : j<i) :
    Scout.taps s z t j=Pipe.input s t j := by
  rw [Scout.taps,f.taps h j l];rfl

theorem Found.agree (f : Found s (i+6) z) (h : Calibrated s) (t d : Nat) :
    Pipe.agree i d (Scout.taps s z t)=Pipe.agree i d (Pipe.input s t) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Pipe.agree,decide_eq_true_eq]
  exact ⟨fun g j => (f.signal h t (i+j.val) (by omega)).symm.trans (g j),
    fun g j => (f.signal h t (i+j.val) (by omega)).trans (g j)⟩

theorem Found.line (f : Found s (u.width+6) z) (h : Calibrated s) (b d n : Nat) :
    Scout.line s z u b d n=Pipe.line s u.phase u.width d b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Scout.line,Pipe.line,ih]
    funext j
    simp only [Pipe.tick,f.agree h,f.signal h _ j.val (by omega)]

theorem Found.hit (f : Found s (u.width+6) z) (h : Calibrated s) (b d n : Nat) :
    Scout.hit s z u b d n=Pipe.hit s u.phase u.width d b n := by
  simp only [Scout.hit,f.line h,Pipe.hit,Pipe.wire]

theorem Found.join (f : Found s (u.width+6) z) (h : Calibrated s) (t : Nat) :
    Scout.join s z u t=Pipe.add s u t := by
  unfold Scout.join Pipe.add
  congr 1
  funext j
  split
  · rfl
  split
  · rw [f.signal h _ _ (by omega)]
  rfl

theorem move_iff (h : Calibrated s) :
    Move s u lag d v ↔
    ∃ b, Wait s (u.width+6) (u.now+lag) b ∧ Pipe.Move s u (b-u.now) d v := by
  constructor
  · rintro ⟨z,f,n,x,y,e⟩
    let b := max (u.now+lag) z.now
    refine ⟨b,⟨z,f,rfl⟩,n,?_⟩
    rw [Nat.add_sub_of_le (show u.now≤b by unfold b;omega)]
    simp only [f.hit h,f.join h] at x y e
    exact ⟨⟨x,y⟩,e⟩
  rintro ⟨b,⟨z,f,rfl⟩,n,⟨x,y⟩,e⟩
  rw [Nat.add_sub_of_le (show u.now≤max (u.now+lag) z.now by omega)] at x y e
  refine ⟨z,f,n,?_⟩
  simp only [f.hit h,f.join h]
  exact ⟨x,y,e⟩

theorem Move.unique (h : Calibrated s) (a : Move s u lag d v) (e : Move s u lag d r) :
    v=r := by
  obtain ⟨b,g,f⟩ := (move_iff h).mp a
  obtain ⟨t,l,y⟩ := (move_iff h).mp e
  rw [←g.unique l] at y
  exact f.unique y

end Rule30.Two.Six.Valve.Scout

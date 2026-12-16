import Rule30.HiddenTileHollySixteenPrime

/-! All thirteen arrivals use the same ray and start time for
the receiver. The western continuation is unconstrained. -/
namespace Rule30.HiddenTile.Holly.Home.Sixteen
open Ivy (secure reached)
open Rotor.Front.Pair.Compass (stock bit)
open Ruler (frame)
open Fir (view)

def date (n : Nat) := 805+10*n
def rail (n : Nat) : Int := -895-9*↑n
def wait (i : Nibble) := 9*delay i
def size (i : Nibble) := 2*delay i+2
def sample (x : Row) (n W : Nat) := view (frame x (date n)) (rail n-↑W)
def Corridor (x : Row) (n : Nat) (i : Nibble) :=
  80≤n ∧ ∃y,Trigger y i ∧ ∀j,rail n-2≤j → x j=y j
def cover (i : Nibble) : Nat := [2315149,592678302,9260598,565,578787,2370713208,35,37042393,9260598,37042393,148169575,144696,148169575,36174,9043,2][i.val]!
def Contact (x : Row) (W : Nat) (i : Nibble) :=
  (∀t,t<wait i → ∀j : Int,↑W≤j → j<↑W+2 → frame x t j=bit (93+11*↑t+(j-↑W))) ∧
  Strip (frame x (wait i)) W (size i) (cover i)

variable {x : Row} {i : Nibble} {n t : Nat} {j : Int}

theorem travel (i : Nibble) (n : Nat) :
    date n+wait i=tick i+10*(n+extra i) ∧
    gap i-3-9*↑(n+extra i:Nat)=rail n+2*↑(delay i)-3 := by
  have := times i
  unfold date wait rail
  omega

theorem Corridor.early (h : Corridor x n i) (l : t<date n+wait i)
    (a : rail n-2≤j) (b : j<rail n+2*delay i) :
    frame x t j=stock (75+t) j := by
  obtain ⟨q,y,g,e⟩ := h
  rw [Ruler.same e _ _ a]
  by_cases u : t<tick i
  · rw [←Rotor.Front.Pair.Compass.DoubleTape.phase,frame,frame]
    apply light_cone
    intro k _ z
    have := times i
    have v := short i
    change delay i≤15 at v
    unfold rail at b
    rw [g.1 _ (by omega),low,if_pos (by omega)]
  have w := travel i n
  have r := secure g.begins (n+extra i) (t-tick i) (by omega) j (by omega)
  rwa [←Ruler.add,show tick i+(t-tick i)=t by omega,show 75+tick i+(t-tick i)=75+t by omega] at r

theorem Corridor.final (h : Corridor x n i)
    (a : rail n-2≤j) (b : j≤rail n+2*delay i+1) :
    frame x (date n+wait i) j=
      if j=rail n+2*delay i then false else stock (75+(date n+wait i)) j := by
  obtain ⟨_,y,g,e⟩ := h
  rw [Ruler.same e _ _ a]
  have w := travel i n
  have z := reached (g.begins.right (n+extra i)).1 j (by omega)
  rwa [←Ruler.add,←w.1,Nat.add_assoc,←w.1,w.2,show rail n+2*delay i-3+3=rail n+2*delay i by omega] at z

theorem Corridor.fence (h : Corridor x n i) (l : t≤date n)
    (a : rail n-2≤j) (b : j<rail n) : frame x t j=stock (75+t) j := by
  by_cases u : t<date n+wait i
  · exact h.early u a (by omega)
  rw [show t=date n+wait i by omega,h.final a (by omega),if_neg (by omega)]

theorem frameView (x : Row) (a j : Int) (t : Nat) :
    frame (view x a) t j=frame x t (a+j) := by
  rw [frame,Fir.view_run,view,frame,Int.add_assoc]

private theorem contactBits : ∀i : Nibble,∀r : Fin 32,r.val<size i →
    (if r.val=2*delay i then false else bit (93+11*↑(wait i)+r.val))=
      (cover i).testBit r.val := by decide +kernel

theorem Corridor.contact (h : Corridor x n i) (W : Nat) : Contact (sample x n W) W i := by
  constructor
  · intro t l j a b
    rw [sample,frameView,←Ruler.add,h.early (by omega) (by omega)
      (by unfold wait at l;omega),stock]
    exact bit.same (by unfold rail date;omega)
  intro r l
  have f := short i
  change delay i≤15 at f
  rw [sample,frameView,←Ruler.add,h.final (by omega) (by unfold size at l;omega),
    stock,bit.same (j:=93+11*↑(wait i)+r) (by unfold rail date wait;omega)]
  simp only [show rail n-↑W+(↑W+↑r)=rail n+2*delay i ↔ r=2*delay i by omega]
  exact contactBits i ⟨r,by unfold size at l;omega⟩ l

end Rule30.HiddenTile.Holly.Home.Sixteen

namespace Rule30.HiddenTile.Holly.Home.Sixteen

open Rotor.Front.Pair.Compass (stock bit)
open Fir (view)

theorem passage {x y : Row} {i : Nibble} {n : Nat}
    (l : 80≤n) (p : ∀j,rail n-2≤j → j<0 → y j=low j)
    (g : Ready x (Launch y) i) : Corridor (start x) n i := by
  have h := launch g
  refine ⟨l,fun j => if j<rail n-2 then low j else start x j,⟨?_,?_⟩,?_⟩
  · intro j r
    dsimp only
    split
    · rfl
    · exact (h.1 _ r).trans (p _ (by omega) r)
  · intro k r
    dsimp only
    rw [if_neg (by unfold rail;omega)]
    exact h.2 k r
  intro j u
  exact (if_neg (by omega)).symm

/-- One western arrangement launches every register value. All
all thirteen possible contacts use the very same moving coordinate. -/
theorem delivered {x y : Row} {i : Nibble} {n : Nat} (W : Nat)
    (l : 80≤n) (p : ∀j,rail n-2≤j → j<0 → y j=low j)
    (g : Ready x (Launch y) i) : Contact (sample (start x) n W) W i :=
  (passage l p g).contact W

theorem dates (i k : Nibble) : wait i=wait k ↔ index i=index k := by
  rw [←distinct];unfold wait;omega


def point (x : Row) (n k : Nat) :=
  run x (1458+10*n+9*k) (↑n-736+11*↑k)

theorem earliest {x y : Row} {i : Nibble} {n : Nat}
    (l : 80≤n) (p : ∀j,rail n-2≤j → j<0 → y j=low j)
    (g : Ready x (Launch y) i) (k : Nat) (u : k≤delay i) :
    point x n k=decide (k<delay i) := by
  have h := passage l p g
  have e : point x n k=Ruler.frame (start x) (date n+9*k) (rail n+2*k) := by
    rw [point,Ruler.frame,start,Fir.view_run,←run_add,view,rail,date]
    congr 1 <;> omega
  rw [e]
  by_cases a : k<delay i
  · rw [h.early (by unfold wait;omega) (by omega) (by omega),stock,
        bit.same (j:=93) (by unfold rail date;omega),decide_eq_true a]
    decide
  rw [show k=delay i by omega,←show wait i=9*delay i by rfl,
    h.final (by omega) (by omega),if_pos rfl,decide_eq_false (by omega : ¬delay i<delay i)]

end Rule30.HiddenTile.Holly.Home.Sixteen
namespace Rule30.HiddenTile.Holly.Home.Sixteen

theorem symbols (a b : Symbol) : wait (entry a)=wait (entry b) ↔ a=b := by
  rw [dates,retained,retained]

theorem carried {x y : Row} {i : Nibble} {m n : Nat}
    (l : 80≤n) (p : ∀j,rail n-2≤j → j<0 → y j=low j)
    (g : Ready x (build m (Launch y)) i) (k : Nat) (u : k≤delay (phase i m)) :
    run x (16*m+1458+10*n+9*k) (-7*↑m+↑n-736+11*↑k)=decide (k<delay (phase i m)) := by
  have h := earliest l p g.after k u
  rw [point,orbit,Fir.view_run,←run_add,Fir.view] at h
  rw [show 16*m+1458+10*n+9*k=16*m+(1458+10*n+9*k) by omega,
      show (-7:Int)*↑m+↑n-736+11*↑k= -7*↑m+(↑n-736+11*↑k) by omega]
  exact h

end Rule30.HiddenTile.Holly.Home.Sixteen

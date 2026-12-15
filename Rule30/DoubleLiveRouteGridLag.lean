import Rule30.DoubleLiveRouteGridTape

/-!
The next return is determined by six fixed move lengths, a frame
length and a label correction. The row provides all variable terms.
No layer number, displacement index or incoming program label
is an argument of the return rule.
-/
namespace Rule30.Two.Grid
open Ray (Label Table State)

abbrev Edge := Option (Nat × Nat)
def destination (q : Nat) (e : Edge) := match e with
  | some (_,j) => j
  | none => q

def horizontal (i : Nat) : Edge → Nat
  | some (0,_) => i+1
  | some (2,_) => i-1
  | _ => i

def vertical (j : Nat) : Edge → Nat
  | some (1,_) => j+1
  | some (4,_) => j-1
  | _ => j

def delta (m h q : Nat) : Edge → Nat
  | none => layer m h
  | some (0,v) => layer m h+v+(m+1)*width h-q
  | some (1,v) => layer m h+v+(m+1)-q
  | some (2,v) => layer m h+v-((m+1)*width h+q)
  | some (4,v) => layer m h+v-((m+1)+q)
  | some (_,v) => layer m h+v-q

def lag (m h : Nat) (z : Row) := 64*(span m*delta m h (pc m z) (choice m z))
def jump (m h : Nat) (z : Row) := run z (lag m h z)

variable {m h t i j x y : Nat} {p : Table m} {s : State m} {z : Row}

def exit (p : Table m) (s : State m) := edge (p s.pc) (decide (0<s.x)) (decide (0<s.y))

structure Cursor (h t x y : Nat) (s : State m) (i j : Nat) : Prop where
  xValue : x+i=h+s.x
  yValue : y+j=h+s.y
  xLow : h≤t+i
  yLow : h≤t+j
  xHigh : i≤h+t
  yHigh : j≤h+t

theorem start_cursor (h : Nat) (s : State m) : Cursor h 0 s.x s.y s h h := by
  constructor <;> omega

theorem Cursor.cap (c : Cursor h t x y s i j) (l : t≤h) :
    i<width h ∧ j<width h := by
  have a := c.xHigh
  have b := c.yHigh
  unfold width;omega

theorem Cursor.packet (c : Cursor h t x y s i j) (l : t≤h) (g : Ready p h x y z) :
    Packet s.pc (p s.pc) (decide (0<s.x)) (decide (0<s.y))
      (run z (date h t i j s.pc)) := by
  have a := c.xValue
  have b := c.yValue
  rw [show decide (0<s.x)=decide (h<x+i) by rw [decide_eq_decide];omega,
    show decide (0<s.y)=decide (h<y+j) by rw [decide_eq_decide];omega]
  exact g.packet l (c.cap l).1 (c.cap l).2 _

theorem Cursor.next (c : Cursor h t x y s i j) (l : t<h) (p : Table m) :
    Cursor h (t+1) x y (step p s) (horizontal i (exit p s)) (vertical j (exit p s)) ∧
    (step p s).pc.val=destination s.pc.val (exit p s) := by
  obtain ⟨a,b,d,e,f,g⟩ := c
  cases v : p s.pc with
  | decX n q =>
    by_cases h : s.x=0
    · simp [exit,step,v,edge,h,horizontal,vertical,destination]
      constructor <;> (try simp) <;> omega
    have w : 0<s.x := by omega
    simp [exit,step,v,edge,h,w,horizontal,vertical,destination]
    constructor <;> (try simp) <;> omega
  | decY n q =>
    by_cases h : s.y=0
    · simp [exit,step,v,edge,h,horizontal,vertical,destination]
      constructor <;> (try simp) <;> omega
    have w : 0<s.y := by omega
    simp [exit,step,v,edge,h,w,horizontal,vertical,destination]
    constructor <;> (try simp) <;> omega
  | _ =>
    simp [exit,step,v,edge,horizontal,vertical,destination]
    constructor <;> (try simp) <;> omega

theorem linear (h t i j : Nat) (q : Label m) :
    address h t i j q=layer m h*t+(m+1)*width h*i+(m+1)*j+q.val := by
  simp only [address,layer,Nat.mul_add,Nat.mul_assoc,← Nat.add_assoc]

theorem inside (t : Nat) (a : i<width h) (b : j<width h) (q : Label m) :
    layer m h*t≤address h t i j q ∧ address h t i j q<layer m h*(t+1) := by
  have w := Nat.mul_le_mul_left (width h) (show i+1≤width h from a)
  rw [Nat.mul_succ] at w
  have g := Nat.mul_le_mul_left (m+1) (show width h*i+j+1≤width h*width h by omega)
  rw [Nat.mul_succ,Nat.mul_add,← Nat.mul_assoc] at g
  change (m+1)*width h*i+(m+1)*j+(m+1)≤layer m h at g
  have := q.isLt
  rw [linear,Nat.mul_succ (layer m h)]
  omega

theorem offset (q r : Label m) (e : Edge) (a : 0<i) (b : 0<j)
    (d : r.val=destination q.val e)
    (v : address h t i j q<address h (t+1) (horizontal i e) (vertical j e) r) :
    address h t i j q+delta m h q.val e=
      address h (t+1) (horizontal i e) (vertical j e) r := by
  have l : (m+1)*width h*(i-1)+(m+1)*width h=(m+1)*width h*i := by
    rw [← Nat.mul_succ,show (i-1).succ=i by omega]
  have u : (m+1)*(j-1)+(m+1)=(m+1)*j := by rw [← Nat.mul_succ,show (j-1).succ=j by omega]
  rw [linear,linear,Nat.mul_succ (layer m h)] at v ⊢
  match e with
  | none | some (0,_) | some (1,_) | some (2,_) | some (3,_) | some (4,_) | some (_+5,_) =>
    simp only [destination,delta,horizontal,vertical,Nat.mul_succ _ i,Nat.mul_succ _ j] at d v ⊢
    omega

theorem Cursor.offset (c : Cursor h t x y s i j) (l : t<h) (p : Table m) :
    let d := delta m h s.pc.val (exit p s)
    0<d ∧ address h t i j s.pc+d=
      address h (t+1) (horizontal i (exit p s)) (vertical j (exit p s)) (step p s).pc := by
  obtain ⟨a,b⟩ := c.cap (Nat.le_of_lt l)
  obtain ⟨n,e⟩ := c.next l p
  obtain ⟨d,y⟩ := n.cap l
  have q := Nat.lt_of_lt_of_le (inside t a b s.pc).2 (inside (t+1) d y (step p s).pc).1
  have r := Grid.offset s.pc (step p s).pc (exit p s)
    (by have := c.xLow;omega) (by have := c.yLow;omega) e q
  dsimp only
  exact ⟨by omega,r⟩

end Rule30.Two.Grid

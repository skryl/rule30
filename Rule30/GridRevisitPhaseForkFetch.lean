import Rule30.GridRevisitPhaseFork

/-!
A live tap generates either the armed state or a high pulse. The
already checked tiles can be rearranged into skip records which
relay both alternatives. A fresh load at the end consumes the arm.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Fetch
open HiddenFollow.Phase HiddenTile
open Bridge (Arrival)
open Ruler (frame)

def skip (b : Bool) : List Tile :=
  (if b then [Tile.downPass,.adapter,.down] else [.adapter,.downPass,.down]) ++
    [.rest,.rest,.rest,.rest,.rest,.rest,.rest]
def force : List Tile :=
  [.upPass,.up,.adapter,.rest,.rest,.rest,.rest,.rest,.rest,.rest]

inductive Op where
  | load (operand : Bool)
  | nand (operand : Bool)
  deriving DecidableEq

def Op.tiles : Op → List Tile
  | .load d => path d
  | .nand d => if d then path true else force

def Op.eval (u : Op) (d : Bool) : Bool :=
  match u with
  | .load a => !d && a
  | .nand a => !(d && a)

structure Job where
  bypass : List Bool
  op : Op
  deriving DecidableEq

def Job.count (e : Job) := e.bypass.length+1
def Job.tiles (e : Job) := e.bypass.flatMap skip ++ e.op.tiles
def Job.size (e : Job) := 12226*e.count
def Job.cost (e : Job) (d : Bool) := 871+9180*e.count+34*(!d).toNat
def Job.eval (e : Job) (d : Bool) := e.op.eval d

theorem skips (b d : Bool) :
    width (skip b)=12226 ∧ shift (skip b)=238 ∧
    result (skip b) (Tap.out d)=Tap.out d ∧ duration (skip b) (Tap.out d)=9180 := by
  cases b <;> cases d <;> decide

theorem terminal (u : Op) (d : Bool) :
    width u.tiles=12226 ∧ shift u.tiles=238 ∧
    result u.tiles (Tap.out d)=out (u.eval d) ∧
    Tap.delay d+duration u.tiles (Tap.out d)=371+9180+34*(!d).toNat+lag (u.eval d) := by
  cases u with
  | load b => cases b <;> cases d <;> decide
  | nand b => cases b <;> cases d <;> decide

theorem append (u v : List Tile) (s : State) :
    width (u++v)=width u+width v ∧ shift (u++v)=shift u+shift v ∧
    result (u++v) s=result v (result u s) ∧
    duration (u++v) s=duration u s+duration v (result u s) := by
  induction u generalizing s with
  | nil => simp [width,shift,result,duration]
  | cons b u ih =>
    obtain ⟨a,c,y,h⟩ := ih (b.next s)
    simp only [List.cons_append,width,shift,result,duration,a,c,y,h,Nat.add_assoc,and_self]

theorem bypasses (v : List Bool) (d : Bool) :
    width (v.flatMap skip)=12226*v.length ∧ shift (v.flatMap skip)=238*v.length ∧
    result (v.flatMap skip) (Tap.out d)=Tap.out d ∧
    duration (v.flatMap skip) (Tap.out d)=9180*v.length := by
  induction v with
  | nil => simp [width,shift,result,duration]
  | cons b v ih =>
    obtain ⟨a,c,y,h⟩ := append (skip b) (v.flatMap skip) (Tap.out d)
    obtain ⟨m,n,r,t⟩ := skips b d
    rw [List.flatMap_cons,List.length_cons,a,c,y,h,m,n,r,t,ih.1,ih.2.1,ih.2.2.1,ih.2.2.2]
    exact ⟨by omega,by omega,rfl,by omega⟩

theorem Job.bounds (e : Job) :
    width e.tiles=e.size ∧ shift e.tiles=238*e.count := by
  obtain ⟨a,b,_,_⟩ := append (e.bypass.flatMap skip) e.op.tiles (Tap.out false)
  obtain ⟨f,g,_,_⟩ := bypasses e.bypass false
  obtain ⟨u,v,_,_⟩ := terminal e.op false
  rw [tiles,a,b,f,g,u,v,size,count]
  exact ⟨by omega,by omega⟩

theorem Job.answer (e : Job) (d : Bool) :
    result e.tiles (Tap.out d)=out (e.eval d) ∧
    Tap.delay d+duration e.tiles (Tap.out d)=e.cost d-500+lag (e.eval d) := by
  obtain ⟨_,_,y,h⟩ := append (e.bypass.flatMap skip) e.op.tiles (Tap.out d)
  obtain ⟨_,_,r,t⟩ := bypasses e.bypass d
  obtain ⟨_,_,u,v⟩ := terminal e.op d
  rw [tiles,y,h,r,t,u,cost,count,eval]
  exact ⟨rfl,by omega⟩

def Stock (x : Row) (j : Int) (p : Nat) (v : List Tile) :=
  Strip x (j-↑(width v)) (width v) (bits v p)
def Idle (x : Row) (j : Int) (p t : Nat) :=
  ∀ i<t, Border (frame x i) j (p+i)

variable {x y : Row} {j : Int} {p q t : Nat} {b : Tile} {v : List Tile}

theorem Stock.congr (h : Stock x j p v) (l : ∀ i<j,x i=y i) : Stock y j p v := by
  intro i e
  rw [←l _ (by omega)]
  exact h i e

theorem Stock.rephase (h : Stock x j p v) (e : p%34=q%34) : Stock x j q v := by
  suffices g : bits v p=bits v q by rwa [Stock,←g]
  clear h
  induction v generalizing p q with
  | nil => rfl
  | cons b v ih => rw [bits,bits,Tile.slab,Tile.slab,e,ih (by omega : (p+b.shift)%34=(q+b.shift)%34)]

theorem stock_cons :
    Stock x j p (b::v) ↔ Strip x (j-↑b.width) b.width (b.slab p) ∧
      Stock x (j-↑b.width) (p+b.shift) v := by
  rw [Stock,Stock,width,bits,
    show j-↑(b.width+width v : Nat)=j-↑b.width-↑(width v) by omega]
  constructor
  · intro h
    constructor
    · intro i l
      have z := h (width v+i) (by omega)
      rwa [Nat.testBit_two_pow_mul_add _ (fits v (p+b.shift)),if_neg (by omega),
        show width v+i-width v=i by omega,
        show j-↑b.width-↑(width v)+↑(width v+i:Nat)=j-↑b.width+↑i by omega] at z
    intro i l
    have z := h i (by omega)
    rwa [Nat.testBit_two_pow_mul_add _ (fits v (p+b.shift)),if_pos l] at z
  rintro ⟨u,w⟩
  rw [Nat.add_comm b.width]
  exact Pace.join w u (fits v (p+b.shift))

theorem Stock.wait (h : Stock x j p v) (a : Idle x j p t) :
    Stock (frame x t) j (p+t) v ∧ Idle x (j-↑(width v)) (p+shift v) t := by
  induction v generalizing j p with
  | nil => simpa [Stock,width,bits,shift,Strip,Idle] using a
  | cons b v ih =>
    rw [stock_cons] at h ⊢
    have q' : Idle x (j-↑b.width) (p+b.shift) t := by
      intro i l
      have u := Tile.wait (t:=i) h.1 (fun r e => a r (by omega))
      have z : 2≤b.width := by cases b <;> decide
      rw [show p+b.shift+i=p+i+b.shift by omega]
      exact ⟨_,fun k d => u k (by omega),(b.parts (p+i)).2.1⟩
    obtain ⟨r,g⟩ := ih h.2 q'
    rw [width,shift,show j-↑(b.width+width v : Nat)=j-↑b.width-↑(width v) by omega,
      ←Nat.add_assoc,show p+t+b.shift=p+b.shift+t by omega]
    exact ⟨⟨Tile.wait h.1 a,r⟩,g⟩

end Rule30.Grid.Revisit.PhaseCounter.Fork.Fetch

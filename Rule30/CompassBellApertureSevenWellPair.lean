import Rule30.CompassBellApertureSevenWellBridge

/-!
The source and the moving physical row share the whole active
right word, including the unbounded suffix of the growing frame.
-/
namespace Rule30.Watched.Control.Seven.Edge.Well
open Twist (half)
open FeedRail
open Spring (drum other)

def prepared (b : Bool) := pack Ripple.keep (half b Spring.seeds)
def extent (x : Nat) := max 77 (x.log2+4)
def launch (x : Nat) :=
  board ((2+extent x).log2+1) (2+extent x) 0 (line 0 (fun _ => false) 0 x)
def tape (σ : Scheme) (b : Bool) := (scanner σ).encode (launch (prepared b))
def initial (σ : Scheme) (b : Bool) := CTS.initial (scanner σ).program (tape σ b)

def Linked (σ : Scheme) (age : Nat) (b : Bool) (s : Row) (a : Config σ) :=
  ∃ x, Onward x ∧ s=build (drum σ.gate) (half b x) ∧
    Ready σ age 0 (pack Ripple.keep (half b x)) a

theorem linked (σ : Scheme) (b : Bool) :
    Linked σ 0 b (Spring.initial σ.gate b) (initial σ b) := by
  let y := prepared b
  have h : Blank (extent y) y := fun i l => short y _ (by unfold extent at l;omega)
  refine ⟨_,Spring.fresh,rfl,(2+extent y).log2+1,0,extent y,fun _ => false,by omega,?_,?_,h,?_⟩
  · unfold extent;omega
  · exact Nat.le_of_lt Nat.lt_log2_self
  exact ((scanner σ).initial (launch y)).symm

variable {age : Nat} {σ : Scheme} {b : Bool} {s : Row} {a : Config σ}

theorem Linked.read (h : Linked σ age b s a) : run s 28 (-1)=b := by
  obtain ⟨x,w,v,_⟩ := h
  have p : Spring.Ready (drum σ.gate) b s := ⟨_,w,v⟩
  exact p.first.probe.1

theorem Linked.cycle (h : Linked σ age b s a) (e : Bool) :
    ∃ c, Exposure σ b e a c ∧
      Linked σ (age+560) (Twist.next σ.gate (b ^^ e)) (Spring.advance s e) c := by
  obtain ⟨x,u,rfl,p⟩ := h
  obtain ⟨z,q,f,y,w,k⟩ := tapPath u b e
  obtain ⟨a1,v,h1⟩ := p.probe f e
  obtain ⟨a2,l,h2⟩ := h1.resume k
  obtain ⟨j,d,m⟩ := Twist.advance σ.gate (b ^^ e) w
  obtain ⟨a3,r,h3⟩ := h2.returning m
  rw [q] at v
  have g : Exposure σ b e a a3 :=
    Journey.post (ev:=some (b,e)) (Journey.post (ev:=some (b,e)) v l) r
  refine ⟨_,g,j,d,?_,h3⟩
  have y0 := (tapRun (other σ.gate) f k).2
  rw [Spring.closed] at y0
  rw [Spring.advance,y0,other]
  exact playRun _ _ m

theorem portNumber (g : Twist.Command) (b : Bool) : (port (setup g) b).val=b.toNat := by
  let t := scanner (setup g)
  change (t.position 0 (Token.ticket b))%t.size=b.toNat
  rw [Nat.mod_eq_of_lt (t.inside _ _),Tag.Table.position,
    show t.boundary 0=0 by rfl,Nat.zero_add]
  cases b <;> rfl

end Rule30.Watched.Control.Seven.Edge.Well

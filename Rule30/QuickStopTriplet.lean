import Rule30.QuickStopFreeCode

/-! A stationary queue with three physical bits at sites 23, 22 and 19. -/
namespace Rule30.Quick.Stop.Free.Port.Triplet

abbrev Word := List Bool
def program : CTS.Program := ⟨2,by decide,fun i => if i.val=0 then [] else [false,true]⟩
abbrev Cfg := CTS.Config program
def config (s : Bool) (w : Word) : Cfg := ⟨⟨s.toNat,by cases s <;> decide⟩,w⟩

-- A local predicate at command boundaries. The alarm itself uses site 3.
def vacant (v : Nat) : Bool :=
  v%32==4 || v%32==21 || v%64==61 || v%128==5 || v%256==52 || v%256==244 ||
    v%512==106 || v%1024==116 || v%4096==362

def decode (q : Nat) : Word :=
  if vacant (q >>> 6) then [] else
  let a := q.testBit 22
  let b := q.testBit 21
  if q.testBit 20 then [a] else
    if q.testBit 11 || q.testBit 13 then [a,b] else [a,b,q.testBit 18]

def pins (q : Nat) := q.testBit 22 && (q.testBit 10 ^^ q.testBit 23)
def face (x : Row) := (low (move x) >>> 1)%2^24
def tape (x : Row) := decode (face x)
def append (x : Row) := pins (face x)
def mark (x : Row) := x (-2)=false ∧ x (-1)=false ∧ x 0=true

theorem pin (x : Row) (k : Nat) (l : k<24) :
    (face x).testBit k=x (1+↑k) := by
  rw [face,←Agree.truncate _ _ _ l,Nat.testBit_shiftRight,low_bit _ (by omega),move]
  congr 1
  omega

theorem contacts (x : Row) :
    tape x=(if vacant (face x >>> 6) then [] else
      if x 21 then [x 23] else if x 12 || x 14 then [x 23,x 22] else [x 23,x 22,x 19]) ∧
      append x=(x 23 && (x 11 ^^ x 24)) := by
  unfold tape decode append pins
  simp only [pin x _ (by decide : 22<24),pin x _ (by decide : 21<24),
    pin x _ (by decide : 20<24),pin x _ (by decide : 11<24),pin x _ (by decide : 13<24),
    pin x _ (by decide : 18<24),pin x _ (by decide : 10<24),pin x _ (by decide : 23<24)]
  exact ⟨rfl,rfl⟩

theorem faceSeed (z : Nat) : face (seedRow z)=z%2^24 := by
  unfold face
  apply Twenty.equal_mod
  intro i l
  rw [Nat.testBit_shiftRight,low_bit _ (by omega),move,
    show 1+↑(1+i:Nat)-1=(1:Int)+↑i by omega,east z 24 _ l]

theorem common {x : Row} (p : Primed x) :
    face x=(0xa5a8e+2^20*operand x)%2^24 := by
  have v := p.2
  rw [face,operand,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
  omega

def Drop (x : Row) := Neutral x ∧ operand x=42
def Write (x : Row) := Neutral x ∧ operand x=79

variable {x : Row}

theorem Drop.read (p : Drop x) : tape x=[false,true] ∧ append x=false := by
  rw [tape,append,common p.1.primed,p.2]
  decide

theorem Write.read (p : Write x) : tape x=[true] ∧ append x=true := by
  rw [tape,append,common p.1.primed,p.2]
  decide

theorem Drop.pop (a : Drop x) : Write (run x 11) := by
  refine ⟨a.1.returned 1,?_⟩
  rw [a.1.toggle.2,a.2]

theorem Write.fill (a : Write x) : Drop (run x 11) := by
  refine ⟨a.1.returned 1,?_⟩
  rw [a.1.toggle.2,a.2]

end Rule30.Quick.Stop.Free.Port.Triplet

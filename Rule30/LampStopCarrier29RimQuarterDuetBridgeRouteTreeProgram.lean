import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteTreePhase

/-! A data-independent layout and the price of every completed subtree.
Only the proof looks up a path. The program is the full list of literals. -/
namespace Rule30.LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Branching
set_option Elab.async false

inductive Token where
  | panel : Nat → Bool → Bool → Token
  | literal : Bool → Token

open Token

def length : Token → Nat
  | panel r _ _ => width r
  | literal _ => 3741

def price : Token → Nat
  | panel r a b => fee r+r*(gate a b).toNat
  | literal b => 91+b.toNat

def rays : List Token → Nat
  | [] => 0
  | t::u => length t+rays u

def periods : List Token → Nat
  | [] => 0
  | t::u => price t+periods u

theorem raysAppend (u v : List Token) : rays (u++v)=rays u+rays v := by
  induction u with
  | nil => simp [rays]
  | cons t u ih => simp only [List.cons_append,rays,ih,Nat.add_assoc]

theorem periodsAppend (u v : List Token) : periods (u++v)=periods u+periods v := by
  induction u with
  | nil => simp [periods]
  | cons t u ih => simp only [List.cons_append,periods,ih,Nat.add_assoc]

def finish (r : Nat) (a b : Bool) :=
  [panel r a (!b),panel r (!a) true,panel (trim r) false false]

def program : {d : Nat} → Tree d → List Token
  | _,.leaf v => [literal v,literal (!v)]
  | d+1,.fork a b l h =>
    panel (weight d) a b :: (program l ++ program h ++ finish (weight d) a b)

variable {d : Nat}

theorem finishCost (r : Nat) (a b : Bool) :
    price (panel r a b)+periods (finish r a b)=3*fee r+r+fee (trim r) := by
  have v := balance a b r
  simp only [periods,price,finish,show gate false false=false by rfl,
    Bool.toNat_false,Nat.mul_zero]
  omega

theorem sizeOfProgram (p : Tree d) :
    rays (program p)=(span d).rays ∧ periods (program p)=(span d).cost := by
  induction p with
  | leaf b => cases b <;> decide
  | @fork d a b l h hl hh =>
    rw [program,rays,periods,raysAppend,raysAppend,periodsAppend,periodsAppend,
      hl.1,hl.2,hh.1,hh.2,stepWidth,stepCost]
    have f := finishCost (weight d) a b
    constructor
    · simp only [rays,length,finish]
      omega
    omega

def reaches (p : Tree d) (u : List Token) :=
  rays u=offset d+wait p ∧ 29*periods u=wait p

/-- The selected literal is at a fixed spatial displacement.
    Both times and ray indices may vary by a whole subtree. -/
theorem address (p : Tree d) :
    ∃u v,program p=u++literal (result p)::v ∧ reaches p u := by
  induction p with
  | leaf b => exact ⟨[],[literal (!b)],rfl,rfl,rfl⟩
  | @fork d a b l h hl hh =>
    have e := (cycleWidth (weight d)).1
    have j := quietCost (weight d)
    cases g : gate a b with
    | false =>
      obtain ⟨u,v,m,z⟩ := hl
      refine ⟨panel (weight d) a b::u, v++program h++finish (weight d) a b,?_,?_⟩
      · simp only [program,result,g,Bool.false_eq_true,if_false,m,List.append_assoc,List.cons_append]
      simp only [reaches,rays,periods,length,price,wait,g,Bool.false_eq_true,if_false,offset,
        Bool.toNat_false,Nat.mul_zero]
      unfold reaches at z
      omega
    | true =>
      obtain ⟨u,v,m,z⟩ := hh
      refine ⟨panel (weight d) a b::(program l++u),v++finish (weight d) a b,?_,?_⟩
      · simp only [program,result,g,if_true,m,List.append_assoc,List.cons_append]
      obtain ⟨a',b'⟩ := sizeOfProgram l
      simp only [reaches,rays,periods,length,price,wait,g,if_true,offset,
        Bool.toNat_true,Nat.mul_one,raysAppend,periodsAppend,a',b']
      unfold reaches at z
      unfold Span.rays weight at *
      omega

def load (p : Tree d) := panel (align d) false false :: program p

theorem located (p : Tree d) :
    ∃u v,load p=u++literal (result p)::v ∧
      rays u+1025=move d+date p ∧ 1025+29*periods u=date p := by
  obtain ⟨u,v,h,f,g⟩ := address p
  refine ⟨panel (align d) false false::u,v,by simp only [load,h,List.cons_append],?_⟩
  have e := (cycleWidth (align d)).1
  have j := quietCost (align d)
  simp only [rays,length,periods,price,show gate false false=false by rfl,
    Bool.toNat_false,Nat.mul_zero,move,date]
  omega

end Rule30.LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Branching

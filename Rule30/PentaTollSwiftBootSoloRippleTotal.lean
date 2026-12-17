import Rule30.PentaTollSwiftBootSoloRippleShared

/-! A single self-delimiting word for arbitrary independent inputs.
Use the length minus one for the total X+Y and the complemented
binary digits for X. This costs linear space in the total. The
terminal word grows by exactly one digit, giving the final Y. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce.Pulse.Ripple.Total
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

def face : Nat → Nat → List Bool
  | 0,_ => []
  | l+1,a => decide (a%2=0)::face l (a/2)

def pack (a b : Nat) := face (a+b+1) a
def decode (w : List Bool) := stage (remaining w) (w.length-1-remaining w)

theorem exactSize (l a : Nat) : (face l a).length=l := by
  induction l generalizing a with
  | zero => rfl
  | succ l ih => rw [face,List.length_cons,ih]

theorem fits (a l : Nat) (k : a<l) : remaining (face l a)=a := by
  induction l generalizing a with
  | zero => omega
  | succ l ih =>
    rw [face,remaining]
    cases l with
    | zero =>
      have : a=0 := by omega
      rw [this]
      rfl
    | succ l =>
      rw [ih _ (by omega)]
      by_cases r : a%2=0 <;> simp [r] <;> omega

theorem fixed (a b : Nat) :
    (pack a b).length=a+b+1 ∧ remaining (pack a b)=a ∧ pack a b≠[] := by
  exact ⟨exactSize _ _,fits _ _ (by omega),List.ne_nil_of_length_pos
    (by rw [pack,exactSize];omega)⟩

theorem input (a b : Nat) : decode (pack a b)=stage a b := by
  obtain ⟨u,v,_⟩ := fixed a b
  rw [decode,u,v,show a+b+1-1-a=b by omega]

theorem unique {w u : List Bool} (a : w.length=u.length) (b : remaining w=remaining u) :
    w=u := by
  induction w generalizing u with
  | nil => cases u <;> simp_all
  | cons c w ih =>
    cases u with
    | nil => simp at a
    | cons d u =>
      simp only [List.length_cons] at a
      rw [remaining,remaining] at b
      cases c <;> cases d <;> simp only [Bool.not_false,Bool.not_true,Bool.toNat_true,
        Bool.toNat_false] at b
      · rw [ih (u:=u) (by omega) (by omega)]
      · omega
      · omega
      · rw [ih (u:=u) (by omega) (by omega)]

variable {x : Row} {a b n : Nat}

theorem update (a b n : Nat) (l : n≤a) :
    digits (pack a b) n=pack (a-n) (b+n) := by
  obtain ⟨c,d,_⟩ := fixed a b
  obtain ⟨s,t,_⟩ := fixed (a-n) (b+n)
  obtain ⟨u,z,_⟩ := width (w:=pack a b) (n:=n) (by omega)
  exact unique (by omega) (by omega)

theorem pass (h : Active x) (q : x 5=true) (l : n≤a)
    (v : Valid x (code (pack a b)) ((a+b+1)*n)) :
    pending x (code (pack a b)) ((a+b+1)*n)=code (pack (a-n) (b+n)) ∧
      source a b (2*n)=decode (pack (a-n) (b+n)) := by
  obtain ⟨c,d,e⟩ := fixed a b
  rw [←c] at v ⊢
  rw [cycles a b n l,input,←update _ _ _ l]
  exact ⟨(shared h q e (n:=n) (by omega) v).1,rfl⟩

def cost (a b : Nat) := (a+b+1)*(a+1)

theorem stop (h : Active x) (q : x 5=true) (v : Valid x (code (pack a b)) (cost a b)) :
    let d := cost a b
    ∃out,pending x (code (pack a b)) d=code out ∧
      source a b (2*(a+1))=⟨2,0,out.length-1⟩ ∧ out.length=a+b+2 ∧
      run x (139074*(d-1)+69541) 3=true ∧
      ∀j,j<d-1 → run x (139074*j+69541) 3=false := by
  dsimp only
  obtain ⟨c,f,e⟩ := fixed a b
  have z : costOne (pack a b)=cost a b := by rw [costOne,c,f,cost]
  rw [←z] at v ⊢
  obtain ⟨k,u,_,g,r⟩ := finish h q e v
  rw [c] at u
  refine ⟨_,k,?_,u,g,r⟩
  rw [halt,u,show a+b+1+1-1=b+a+1 by omega]

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce.Pulse.Ripple.Total

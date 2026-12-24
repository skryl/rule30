import Rule30.CouplerStripeSwitchReturn

/-! Two independently populated lanes on a fixed periodic row.
Each bit changes one literal cell. The first occupied pair agrees
with the required west of a switch. -/
namespace Rule30.WriteChain.Switch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)

abbrev Lane := Nat → Bool

def entries (a b : Lane) (j : Int) :=
  if j<0 then background j
  else if j%980=0 then !a (j.toNat/980)
  else if j%980=15 then b (j.toNat/980)
  else background j

def offset (i : Nat) : Int := 980*↑i
def focus (x : Row) (i : Nat) (j : Int) := x (offset i+j)
def pair (q r : Bool) : Input := ⟨false,!q,r,false,true,true⟩

def Empty (a b : Lane) (n : Nat) := ∀i,i<n → a i=false ∧ b i=false
def Occupied (a b : Lane) (n : Nat) := a n=true ∨ b n=true

variable {a b : Lane} {n : Nat}

theorem translated (x : Row) (i t : Nat) (j : Int) :
    ray (focus x i) t j=ray x t (offset i+j) := by
  induction t generalizing j with
  | zero => simp [ray,Rule30.run,focus]
  | succ t ih =>
    rw [Carrier.advance,Carrier.advance x,ih,ih,ih,
      show offset i+(j-2)=offset i+j-2 by omega,show offset i+(j-1)=offset i+j-1 by omega]

theorem sameBase (i j : Int) (e : i%980=j%980) : background i=background j := by
  rw [background,background,show address i=address j by unfold address;omega]

theorem vacant (a b : Lane) (j : Int)
    (h : 0≤j → a (j.toNat/980)=false ∧ b (j.toNat/980)=false) :
    entries a b j=background j := by
  unfold entries
  split
  · rfl
  have z := h (by omega)
  split
  · rename_i q
    rw [z.1,sameBase j 0 (by omega)]
    decide
  split
  · rename_i q
    rw [z.2,sameBase j 15 (by omega)]
    decide
  rfl

theorem finite (a b : Lane) (n : Nat) (h : ∀i,n≤i → a i=false ∧ b i=false) (j : Int)
    (u : j<0 ∨ offset n≤j) : entries a b j=background j := by
  apply vacant
  intro l
  exact h _ (by unfold offset at u;omega)

theorem literal (a b : Lane) (i : Nat) :
    entries a b (offset i)=(!a i) ∧ entries a b (offset i+15)=b i := by
  unfold entries offset
  rw [if_neg (by omega),if_pos (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),
    show (980*↑i:Int).toNat/980=i by omega,show (980*↑i+15:Int).toNat/980=i by omega]
  exact ⟨rfl,rfl⟩

theorem Empty.earlier (h : Empty a b n) (j : Int) (l : j<offset n) :
    entries a b j=background j := by
  apply vacant
  intro u
  exact h _ (by unfold offset at l;omega)

theorem Empty.ready (h : Empty a b n) :
    (pair (a n) (b n)).Ready (focus (entries a b) n) := by
  intro j l
  have r : j≤49 := by have q := (pair (a n) (b n)).bounds;omega
  unfold focus Input.initial
  have e := sameBase (offset n+j) j (by unfold offset;omega)
  by_cases w : j<0
  · rw [h.earlier _ (by omega),e]
    by_cases k : j= -1
    · subst j;simp [pair,show background (-1)=false by decide]
    simp [k,show j≠0 by omega,show j≠15 by omega,show j≠16 by omega,show j≠17 by omega,
      show j≠18 by omega]
  by_cases v : j=0
  · subst j;rw [Int.add_zero,(literal a b n).1];simp [pair]
  by_cases g : j=15
  · subst j;rw [(literal a b n).2];simp [pair]
  rw [entries,if_neg (by unfold offset;omega),if_neg (by unfold offset;omega),
    if_neg (by unfold offset;omega),e]
  by_cases y : j=16
  · subst j;simp [pair,show background 16=false by decide]
  by_cases y' : j=17
  · subst j;simp [pair,show background 17=true by decide]
  by_cases y'' : j=18
  · subst j;simp [pair,show background 18=true by decide]
  simp [show j≠ -1 by omega,v,g,y,y',y'']

end Rule30.WriteChain.Switch

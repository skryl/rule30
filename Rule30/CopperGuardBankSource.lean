import Rule30.CopperGuardBankScan

/-!
Read any entry of one table. First generate its four-bit heading
and a coded suffix. Reading these symbols in turn produces the
same decision as the head of a second generated queue at a common
source phase. No intervening input survives either scan.
-/
namespace Rule30.Copper.GuardBank
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Siren (after)
open Queue.Flare.Focus.Path (state live plus)

def current (t x : Word) := state (program t) (input x)
def stop (t y : Word) := finish t+1+room y

variable {t x y : Word} {b : Bool} (e : t=x++b::y)
include e

theorem generated :
    current t x (index x)=cfg t (index x) (output b y) := by
  let r := pre x (b::y)++[output b y]
  have a : Slice t 0 r := by
    refine ⟨[],post y++crown t::blank t,rfl,?_⟩
    rw [rules,show stages t=pre x (b::y)++stages (b::y) by rw [e,(split ..).1],stages]
    simp [r,post]
  have l : r.length=(input x).length := by simp [r,(split x (b::y)).2.1,size,index]
  have h := scan a l []
  rw [List.append_nil,Nat.zero_add,List.nil_append,size,writes] at h
  exact h

theorem regrown :
    current t x (finish t)=cfg t (finish t) (packet b y) := by
  have a : Slice t (index x) (post y) := by
    refine ⟨pre x (b::y)++[output b y],crown t::blank t,?_,?_⟩
    · simp [(split x (b::y)).2.1,index]
    rw [rules,show stages t=pre x (b::y)++stages (b::y) by rw [e,(split ..).1],stages]
    simp [post]
  have l : (post y).length=(output b y).length := by
    simp [post,output,stageCount,(length _).2]
  have z : index x+(output b y).length=finish t := by
    rw [e,index,output]
    simp only [List.length_cons,(length _).2,finish,List.length_append]
    omega
  have h := scan a l []
  rw [List.append_nil,List.nil_append,z,again] at h
  have r : current t x (finish t)=after (current t x (index x)) (output b y).length := by
    rw [←z];exact plus _ _ _
  rw [r,generated e,h]

theorem capacity : 1+room y≤room t := by
  rw [e]
  clear e
  induction x with
  | nil => simp [room,extra];omega
  | cons c x ih =>
    simp only [room,List.cons_append,extra,List.length_append] at *
    omega

theorem ahead : index x<finish t := by
  rw [e]
  simp only [index,finish,List.length_append,List.length_cons]
  omega

omit e

theorem reset (t : Word) : Slice t (finish t) [crown t] :=
  ⟨stages t,blank t,stageCount _,by simp [rules]⟩

theorem copies {α : Type} (i j : Nat) (a : α) :
    List.replicate (i+j) a=List.replicate i a++List.replicate j a := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_add,List.replicate_succ,ih]
    conv => rhs;rw [List.replicate_succ,List.cons_append]

theorem inactive (t : Word) {w : Word} (h : w.length≤room t) :
    after (cfg t (finish t+1) w) w.length=cfg t (finish t+1+w.length) [] := by
  let r := List.replicate w.length ([]:Word)
  have a : Slice t (finish t+1) r := by
    refine ⟨stages t++[crown t],List.replicate (room t-w.length) [],by simp [stageCount],?_⟩
    have z : blank t=r++List.replicate (room t-w.length) [] := by
      unfold blank r
      conv => lhs;rw [←Nat.add_sub_of_le h,copies]
    rw [rules,z]
    simp
  have v := scan a (w:=w) (List.length_replicate) []
  have g (u : Word) : products (List.replicate u.length ([]:Word)) u=[] := by
    induction u with
    | nil => rfl
    | cons b u ih => cases b <;> simp [List.replicate_succ,products,ih]
  rw [List.append_nil,List.nil_append,g] at v
  exact v

theorem empty (a : t=x++false::y) :
    CTS.halted (current t x (stop t y)) := by
  have r : current t x (stop t y)=after (current t x (finish t)) (1+room y) := by
    rw [stop,Nat.add_assoc];exact plus _ _ _
  rw [r,regrown a,Siren.add]
  change CTS.halted (after (CTS.next (cfg t (finish t) (false::extra y))) (extra y).length)
  rw [(reset t).step,if_neg Bool.false_ne_true,List.append_nil,
    inactive _ (Nat.le_trans (Nat.le_add_left ..) (capacity a))]
  rfl

end Rule30.Copper.GuardBank

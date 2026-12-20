import Rule30.TrackSpoolSwitchFixed

/-! Interpret the first substitution of Switch for an actual Track
compiler. The date and the sampling addresses depend on the input
width and the fixed table. Extract every output bit by reading the
second cell of each observed eight-cell X record. No controller
state or decoded counter is needed to do that. -/
namespace Rule30.TrackSpool.Switch.Command
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 1800000

def index (n : Nat) := 2*((factor n).1+2)
def instant (P : Word) (n : Nat) := clock P n (index n)
def screen (P : Word) (z : Int) (u : Word) :=
  run (seed P z u) (instant P u.length)
def shown (P : Word) (z : Int) (n : Nat) (x : Row) := observe P x z n (index n)
def unpack (w : Word) : Word :=
  List.ofFn fun j : Fin (w.length/8) => (w[8*j.val+1]?).getD false
def result (P : Word) (z : Int) (n : Nat) (x : Row) := unpack (shown P z n x).tape

theorem inRange (n : Nat) : index n+3=limit n := by unfold index limit;omega

theorem cell (v : Word) (j : Nat) (l : j<v.length) :
    (Weave.input v)[8*j+1]?=v[j]? := by
  induction v generalizing j with
  | nil => simp at l
  | cons b v ih =>
    rw [Weave.input,List.flatMap_cons,←Weave.input]
    cases j with
    | zero =>
      rw [List.getElem?_append_left (by cases b <;> decide)]
      cases b <;> rfl
    | succ j =>
      have w : (Weave.letter b).length=8 := by cases b <;> rfl
      rw [List.getElem?_append_right (by omega),w,show 8*(j+1)+1-8=8*j+1 by omega,
        List.getElem?_cons_succ,ih j (by simp at l;omega)]

theorem recover (v : Word) : unpack (Weave.input v)=v := by
  apply List.ext_getElem
  · rw [unpack,List.length_ofFn,Weave.length];omega
  intro j _ l
  unfold unpack
  rw [List.getElem_ofFn]
  simp only [cell v j l,List.getElem?_eq_getElem l,Option.getD_some]

theorem depth (h t : Nat) : (factor (full h t)).1=h := by
  induction h with
  | zero =>
    rw [full,Nat.pow_zero,Nat.one_mul,factor,dif_neg (by omega)]
  | succ h ih =>
    have p : 0<full h t := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
    rw [show full (h+1) t=2*full h t by rw [full,full,Nat.pow_succ',Nat.mul_assoc],
      factor,dif_pos (by omega),Nat.mul_div_cancel_left _ (by decide)]
    exact congrArg Nat.succ ih

theorem exactDepth {h n : Nat} (l : n%2^(h+2)=2^h) : (factor n).1=h := by
  let t := n/2^(h+2)
  have e : n=full h (2*t) := by
    have k : 2^(h+2)*t+2^h=n := by rw [←l];exact Nat.div_add_mod _ _
    rw [full,Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,←Nat.mul_assoc,
      ←Nat.pow_succ,←Nat.pow_succ,k]
  rw [e,depth]

variable {α : Type} (a : Track.Alphabet α) (c : Track.Controller α)

theorem lengthParity : (a.program c).length%2=0 := by
  rw [Track.Alphabet.program_length,Track.Alphabet.size,Nat.mul_assoc];omega

theorem present : a.program c≠[] := by
  rw [←List.length_pos_iff,Track.Alphabet.program_length]
  exact a.size_pos c

theorem command (z : Int) {w : List α} {u : Word}
    (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (ready : Track.Ready c w) (loaded : a.Represents c w u) :
    let P := a.program c
    let x := screen P z u
    let v := result P z u.length x
    shown P z u.length x=source P v ∧
      (if Track.kind c w = .halt then ∃n,v=List.replicate n false
       else a.Represents c (Track.step c w) v) := by
  obtain ⟨h,l,q⟩ := a.simulate c ne ready loaded
  have e : index u.length=2*(h+2) := by rw [index,exactDepth l]
  have s : shown (a.program c) z u.length (screen (a.program c) z u)=
      source (a.program c) (Track.Select (a.program c) u h) := by
    rw [shown,screen,instant,actual _ (present a c) (lengthParity a c)
      _ (by have := inRange u.length;omega),Code.source,e,source,Weave.at_round,
      Weave.Machine.simulated,Track.selected _ _ h l]
    rfl
  dsimp only
  rw [result,s,show (source (a.program c) (Track.Select (a.program c) u h)).tape=
      Weave.input (Track.Select (a.program c) u h) from rfl,recover]
  exact ⟨rfl,q⟩

end Rule30.TrackSpool.Switch.Command

import Rule30.QuickLibraryLookupReplay

/-!
The first contact of a fixed ten-site detector selects a bit from a
separately loaded finite table. Thirteen ticks later the same station
has that bit. A one-bit input change can choose opposite ends of a
table of any length.
-/
namespace Rule30.Quick.Seven.Library.Braid.Lookup
open Packet Pace
set_option exponentiation.threshold 300

def bank (u : List Bool) : Table := fun i => u[i]?.getD false

def board (a : Bool) (s : List Record) (u : List Bool) :=
  machine.row (encode a s (bank u))

def report (x : Row) (t : Nat) (b : Bool) :=
  (∀ i<t, ¬Pace.marker.fires (run x i)) ∧ Pace.marker.fires (run x t) ∧
  run x (t+13) 0=b

theorem answer (a : Bool) (s : List Record) (u : List Bool) (t : Nat) (b : Bool) :
    report (board a s u) t b ↔ t=contact a s ∧ b=bank u (score a s) := by
  have h := (loaded a s (bank u)).read
  rw [board,encoded,report]
  constructor
  · rintro ⟨early,here,read⟩
    have e : t=contact a s := by
      by_cases l : t<contact a s
      · exact (h.1 t l here).elim
      by_cases g : contact a s<t
      · exact (early _ g h.2.1).elim
      omega
    subst t
    exact ⟨rfl,read.symm.trans h.2.2.2.2⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨h.1,h.2.1,h.2.2.2.2⟩

theorem complete (a : Bool) (s : List Record) (u : List Bool) (len : u.length=s.length+1) :
    let x := board a s u
    let t := contact a s
    let h := score a s
    let b := u[h]'(by have := score_bound a s;omega)
    report x t b ∧ t+96*h=1920*s.length+455 ∧
      x (low s.length+96*↑h+85)=b ∧ run x (t+1) (-10)=b ∧ run x (t+13) (-1)=(!b) := by
  have bound := score_bound a s
  have eq : bank u (score a s)=u[score a s]'(by omega) := by
    rw [bank,List.getElem?_eq_getElem (by omega)]
    rfl
  simp only
  refine ⟨(answer _ _ _ _ _).mpr ⟨rfl,eq.symm⟩,contact_time a s,?_⟩
  have h := (loaded a s (bank u)).read
  rw [board,encoded,←eq]
  exact ⟨literal a s _ _ bound,h.2.2.1,h.2.2.2.1⟩

def choose (n : Nat) (b : Bool) : List Record :=
  (b,false)::List.replicate n (false,true)

theorem endpoints (n : Nat) (b : Bool) :
    score false (choose n b)=if b then n+1 else 0 := by
  have e (m : Nat) : score b (List.replicate m (false,true))=if b then m else 0 := by
    induction m with
    | zero => simp [score]
    | succ m ih =>
      rw [List.replicate_succ,score,show select b (false,true)=b by cases b <;> rfl,ih]
      cases b <;> simp [Bool.toNat,Nat.add_comm]
  rw [choose,score,show select false (b,false)=b by rfl,e]
  cases b <;> simp [Bool.toNat,Nat.add_comm]

theorem one_site (n : Nat) (u : List Bool) (b : Bool) (i : Int) :
    board false (choose n b) u i =
      if i=origin (n+1)-79 then b else board false (choose n false) u i := by
  rw [board,board,encoded,encoded]
  simp only [row,choose,List.length_cons,List.length_replicate]
  by_cases high : origin (n+1)≤i
  · simp only [if_pos high,if_neg (show i≠origin (n+1)-79 by omega)]
  rw [if_neg high,if_neg high]
  by_cases inside : 25≤i
  · rw [if_pos inside,if_pos inside]
    simp only [script,paint,Tile.width,Tile.init]
    by_cases data : origin (n+1)-↑(274:Nat)≤i
    · simp only [if_pos data,initial_bits]
      by_cases e : i=origin (n+1)-79
      · simp only [if_pos e,if_pos (show (i-(origin (n+1)-↑(274:Nat))).toNat=195 by omega)]
      simp only [if_neg (show (i-(origin (n+1)-↑(274:Nat))).toNat≠195 by omega),if_neg e]
    simp only [if_neg data,if_neg (show i≠origin (n+1)-79 by omega)]
  rw [if_neg inside,if_neg inside,if_neg (by unfold origin;omega)]

theorem route (n : Nat) (u : List Bool) (b : Bool) :
    report (board false (choose n b) u) (contact false (choose n b))
      (bank u (if b then n+1 else 0)) := by
  rw [answer,endpoints]
  exact ⟨rfl,rfl⟩

end Rule30.Quick.Seven.Library.Braid.Lookup

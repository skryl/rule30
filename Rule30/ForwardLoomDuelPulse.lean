import Rule30.ForwardLoomDuelWest

/-! A genuine two-input comparison. The packet's start site depends
on j alone. The receiver's countdown depends on k alone. -/
namespace Rule30.ForwardLoom.Duel
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word)
open Switch (State splitWord)

def number (j : Nat) := 1+11*j
def arrive (k : Nat) := 286*k
def finish (j k : Nat) := arrive (min j k)+if j=k then 53 else 42
def Accept (j k : Nat) (b : Bool) := j≠k ∨ (b ^^ Toggle.mark j)=true
def Outcome (x : Row) (t : Nat) (a : Prop) :=
  (a → first x t) ∧ (¬a → ¬rings x)

variable {x : Row} {j k d t : Nat} {a : Prop} {b : Bool}

theorem Outcome.before (u : Outcome (join (run x d) t) k a)
    (h : ∀ s<d,Clear (run x s) (d+t-s)) :
    Outcome (join x (d+t)) (d+k) a := by
  have eq : run (join x (d+t)) d=join (run x d) t := by
    rw [countdown (by omega) h,show d+t-d=t by omega]
  have prev (s : Nat) (hs : s<d) : ¬lit (run (join x (d+t)) s) := by
    rw [countdown (by omega) (fun z hz => h z (by omega))]
    exact (h s hs).dark
  constructor
  · intro e
    apply first.shift _ prev
    rw [eq]
    exact u.1 e
  rintro e ⟨s,g⟩
  by_cases l : s<d
  · exact prev _ l g
  rw [show s=d+(s-d) by omega,run_add,eq] at g
  exact u.2 e ⟨_,g⟩

theorem contact {v : State} (h : word x 21 8=enter v) : Key (join x 0) v := by
  have l : word (join x 0) 11 10=word (west 0) 11 10 :=
    Center.words_equal fun i hi => by rw [join,if_pos (by dsimp [ray];omega)]
  have u : word (join x 0) 21 8=word x 21 8 :=
    Center.words_equal fun i hi => by rw [join,if_neg (by dsimp [ray];omega)]
  constructor
  · intro i hi
    rw [join,if_pos (by dsimp [ray];omega)]
    simp only [west]
    rw [if_neg (by omega),plain]
    apply same
    omega
  rw [show 18=10+8 from rfl,splitWord,l,
      show (11:Int)+↑(10:Nat)=21 by decide,u,h,
      show word (west 0) 11 10=545 by decide +kernel]

theorem travel (h : Toggle.Packet x (number j) b) :
    Toggle.Packet (run x (arrive j)) 1 (b ^^ Toggle.mark j) := by
  have q : Toggle.Packet x (1+11*j) b := h
  have r := q.travel
  rw [show 26*(11*j)=arrive j by dsimp [arrive];omega,
      show Toggle.mark (11*j)=Toggle.mark j by dsimp [Toggle.mark];congr 2;omega] at r
  exact r

theorem coincide (h : Toggle.Packet x 1 b) :
    Outcome (join x 0) 53 (b=true) := by
  have q := h.read
  have r : word x 21 8=word x (Toggle.atSite 1) 10%2^8 :=
    (Register.clip _ _ (by decide : 8≤10)).symm
  cases b
  · refine ⟨by simp,fun _ => Key.lock (contact ?_)⟩
    rcases (show _ ∨ _ from q) with e | e <;> rw [r,e] <;> decide
  refine ⟨fun _ => Key.hit (contact ?_),by simp⟩
  rw [r,show word x (Toggle.atSite 1) 10=609 from q]
  decide

theorem clearPacket (h : Toggle.Packet x (number j) b)
    (e : t<arrive j) (c : t<arrive k) : Clear (run x t) (arrive k-t) := by
  intro i hi
  rw [(h.wave.run t).1 i (by dsimp [number,center,site,arrive] at *;omega),plain]
  apply same
  dsimp [phase,center,site,number,arrive] at *
  omega

theorem empty (h : Toggle.Packet x (number j) b) (e : k<j) :
    first (join (run x (arrive k)) 0) 42 := by
  have r : word (run x (arrive k)) 21 8=word (plain 0) 21 8 := by
    apply Center.words_equal
    intro i hi
    rw [(h.wave.run (arrive k)).1 _ (by dsimp [arrive,number,site,center];omega),plain]
    apply same
    dsimp [arrive,number,site,center,phase]
    omega
  apply Key.miss
  apply contact
  rw [r]
  decide +kernel

theorem compare (h : Toggle.Packet x (number j) b) (k : Nat) :
    Outcome (join x (arrive k)) (finish j k) (Accept j k b) := by
  by_cases g : j=k
  · subst k
    rw [finish,Nat.min_self,if_pos rfl]; simp only [Accept,ne_eq,not_true_eq_false, false_or]
    have f := (coincide (travel h)).before
      (fun s hs => by rw [Nat.add_zero];exact clearPacket h hs hs)
    rw [Nat.add_zero] at f
    exact f
  have yes : Accept j k b := Or.inl g
  rw [finish,if_neg g]
  by_cases l : j<k
  · rw [Nat.min_eq_left (by omega : j≤k)]
    refine ⟨fun _ => ?_, fun e => False.elim (e yes)⟩
    rw [show arrive j+42=16+26*number j by dsimp [arrive,number];omega]
    exact early h.report (by dsimp [arrive,number];omega)
  rw [Nat.min_eq_right (by omega : k≤j)]
  have q : Outcome (join (run x (arrive k)) 0) 42 (Accept j k b) :=
    ⟨fun _ => empty h (by omega),fun e => False.elim (e yes)⟩
  have f := q.before (fun s hs => by
    rw [Nat.add_zero]
    exact clearPacket h (by dsimp [arrive] at *;omega) hs)
  rw [Nat.add_zero] at f
  exact f

end Rule30.ForwardLoom.Duel

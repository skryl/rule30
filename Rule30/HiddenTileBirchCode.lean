import Rule30.HiddenTileBirchChain
import Rule30.HiddenTileRestartCode

/-! Finite input for arbitrarily many successive stages.
Packing uses the same two periodic tails for every list. -/
namespace Rule30.HiddenTile.Birch
open Restart (Past pause gap edge base)
open Rotor.Front.Pair.Compass.Queue.Flare

def pack : List Job → List Bool
  | [] => []
  | e::es => e.1::e.2::pack es

def jobs : List Bool → List Job
  | [] => []
  | [a] => [(a,false)]
  | a::b::w => (a,b)::jobs w

theorem unpack (es : List Job) : jobs (pack es)=es := by
  induction es with
  | nil => rfl
  | cons e es ih => rw [pack,jobs,ih]

theorem west (es : List Job) : Past (chain es) (base (period*es.length)) := by
  induction es with
  | nil => exact fun i _ => rfl
  | cons e es ih =>
    let b := base (period*es.length)
    have l : b≤ -22 := by unfold b base;omega
    have p : Past (mouth (chain es)) (b-4*↑(gap 4800)) := by
      intro i hi
      rw [mouth,if_pos (by unfold Restart.edge;omega)]
      exact ih.underneath (j:=(↑(4800:Nat):Int)-11) (by unfold base;omega) (pause 4800) _ i hi
    have v := p.underneath (j:= -1) (by omega) pulse 4711
    rw [List.length_cons,Nat.mul_succ,
      show base (period*es.length+period)=b-4*↑(gap 4800)-4*↑(4711:Nat) by
        unfold b base period;omega]
    intro i hi
    rw [chain,plant,if_pos (by omega)]
    exact v i hi

def code := Restart.install (fun w => period*(jobs w).length)
  (fun _ => 4789) (fun w => chain (jobs w))

theorem initial (w : List Bool) : State (jobs w) (code.row w) :=
  Restart.installed (size:=fun w => period*(jobs w).length)
    (endAt:=fun _ => 4789) (row:=fun w => chain (jobs w)) (w:=w) (west (jobs w))

def board (es : List Job) := code.row (pack es)

theorem placed (es : List Job) : State es (board es) := by
  have h := initial (pack es)
  rw [unpack] at h
  exact h

theorem length (es : List Job) :
    (code.data (pack es)).length=4811+105644*es.length := by
  simp only [code,Restart.install,List.length_ofFn,unpack,base]
  change (4789-(-22-4*↑(26411*es.length:Nat)):Int).toNat=_
  omega

theorem encoded (es : List Job) (t : Nat) :
    detector.fires (run (board es) t) ↔ timeline es t :=
  (placed es).complete t

theorem border (es : List Job) (i : Int) (h : 4789≤i) :
    board es i=Station.code.right.read (i-4789).toNat := by
  rw [board,Encoding.row]
  simp only [code,Restart.install,List.length_ofFn,base]
  rw [if_neg (by omega),dif_neg (by omega)]
  congr 1
  omega

theorem sameLow (es : List Job) (a b : Bool) (i : Int) (l : i<45) :
    board ((a,b)::es) i=board ((false,false)::es) i := by
  rw [placed _ _ (by omega),placed ((false,false)::es) _ (by omega),chain,chain,plant,plant]
  split
  · rfl
  exact Reed.sameLow a b _ l

theorem packet {u v : Job} {j : Int} (l : 0≤j) (h : j<4789)
    (g : Mast.flip (Reed.start u.1 u.2) j=Reed.start v.1 v.2) (es : List Job) :
    Mast.flip (board (u::es)) j=board (v::es) := by
  funext i
  rw [Mast.flip]
  by_cases d : i<4789
  · rw [placed _ i (by omega),placed (v::es) i (by omega),chain,chain,plant,plant]
    by_cases m : i< -4712
    · rw [if_neg (show i≠j by omega),if_pos m,if_pos m]
    rw [if_neg m,if_neg m]
    exact congrFun g i
  rw [if_neg (by omega),border _ _ (by omega),border _ _ (by omega)]

theorem oneBit (a : Bool) (es : List Job) :
    Mast.flip (board ((a,false)::es)) (45+↑(Retry.second a))=board ((a,true)::es) :=
  packet (u:=(a,false)) (v:=(a,true)) (j:=45+↑(Retry.second a))
    (by omega) (by cases a <;> decide) (Reed.oneBit a) es

theorem firstBit (es : List Job) :
    Mast.flip (board ((true,true)::es)) 77=board ((false,true)::es) :=
  packet (u:=(true,true)) (v:=(false,true)) (j:=77)
    (by decide) (by decide) Reed.firstBit es

end Rule30.HiddenTile.Birch

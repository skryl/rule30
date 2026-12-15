import Rule30.HiddenTileAlderChain
import Rule30.HiddenTileRestartCode

/-! Finite input for arbitrarily many successive stages.
Packing uses the same two periodic tails for every list. -/
namespace Rule30.HiddenTile.Alder
open Restart (Past pause gap edge base)
open Rotor.Front.Pair.Compass.Queue.Flare

def pack : List Job → List Bool
  | [] => []
  | e::es => e.1::e.2.1::e.2.2::pack es

def jobs : List Bool → List Job
  | [] => []
  | [a] => [(a,false,false)]
  | [a,b] => [(a,b,false)]
  | a::b::d::w => (a,b,d)::jobs w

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
    have p : Past (mouth e.2.2 (chain es)) (b-4*↑(gap 5000)) := by
      intro i hi
      rw [mouth,if_pos (by unfold Restart.edge;omega)]
      exact ih.underneath (j:=(↑(5000:Nat):Int)-11) (by unfold base;omega) (pause 5000) _ i hi
    have v := p.underneath (j:= -1) (by omega) pulse 4849
    rw [List.length_cons,Nat.mul_succ,
      show base (period*es.length+period)=b-4*↑(gap 5000)-4*↑(4849:Nat) by
        unfold b base period;omega]
    intro i hi
    rw [chain,plant,if_pos (by omega)]
    exact v i hi

def code := Restart.install (fun w => period*(jobs w).length)
  (fun _ => 4989) (fun w => chain (jobs w))

theorem initial (w : List Bool) : State (jobs w) (code.row w) :=
  Restart.installed (size:=fun w => period*(jobs w).length)
    (endAt:=fun _ => 4989) (row:=fun w => chain (jobs w)) (w:=w) (west (jobs w))

def board (es : List Job) := code.row (pack es)

theorem placed (es : List Job) : State es (board es) := by
  have h := initial (pack es)
  rw [unpack] at h
  exact h

theorem length (es : List Job) :
    (code.data (pack es)).length=5011+109796*es.length := by
  simp only [code,Restart.install,List.length_ofFn,unpack,base]
  change (4989-(-22-4*↑(27449*es.length:Nat)):Int).toNat=_
  omega

theorem encoded (es : List Job) (t : Nat) :
    detector.fires (run (board es) t) ↔ timeline es t :=
  (placed es).complete t

theorem border (es : List Job) (i : Int) (h : 4989≤i) :
    board es i=Station.code.right.read (i-4989).toNat := by
  rw [board,Encoding.row]
  simp only [code,Restart.install,List.length_ofFn,base]
  rw [if_neg (by omega),dif_neg (by omega)]
  congr 1
  omega

theorem sameLow (es : List Job) (a b d : Bool) (i : Int) (l : i<45) :
    board ((a,b,d)::es) i=board ((false,false,d)::es) i := by
  rw [placed _ _ (by omega),placed ((false,false,d)::es) _ (by omega),
    chain,chain,plant,plant]
  split
  · rfl
  exact Reed.sameLow a b _ l

theorem oneBit (a d : Bool) (es : List Job) :
    Mast.flip (board ((a,false,d)::es)) (45+↑(Retry.second a))=board ((a,true,d)::es) := by
  have l : 0≤(45:Int)+↑(Retry.second a) := by omega
  have h : (45:Int)+↑(Retry.second a)<4989 := by cases a <;> decide
  funext i
  rw [Mast.flip]
  by_cases g : i<4989
  · rw [placed _ i (by omega),placed ((a,true,d)::es) i (by omega),chain,chain,plant,plant]
    by_cases m : i< -4850
    · rw [if_neg (show i≠45+↑(Retry.second a) by omega),if_pos m,if_pos m]
    rw [if_neg m,if_neg m]
    exact congrFun (Reed.oneBit a) i
  rw [if_neg (by omega),border _ _ (by omega),border _ _ (by omega)]

end Rule30.HiddenTile.Alder

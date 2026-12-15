import Rule30.TwoReachRaceBudget
import Rule30.TwoReachRaceTie

/-!
A genuine finite patch for every given pair of shapes and plan,
common in size to all choices of both programs and all covered
operands. The cutoff is generally existential. When each program
has at most four labels the existing height theorem makes this
bound effective.
-/
namespace Rule30.Two.Reach.Race
open Feedback.Five (State)
open Feedback.Five.Serial (Input words)
open First
open First.Resident (Silent reach)

variable {d e : Shape} {k : Nat} (x : Job d) (y : Job e) (p : Plan)

theorem extension (a : d.Total k) (b : e.Total k) (n : Nat) :
    (code d e p (k+n)).map (value x y)=
      (code d e p k).map (value x y)++List.replicate (5*n) false := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc,code,Flow.series,List.append_assoc,List.map_append,
      ← code,ih,stages,idle d e p a b (by omega),List.nil_append,Nat.mul_succ,
      Feedback.Five.Serial.repeat_add,List.append_assoc]
    rfl

theorem silent (a : d.Total k) (b : e.Total k) :
    Silent (feed x y p) (count d e p k) := by
  intro i l
  have v := aligned x y p (k+(i+1))
  rw [extension x y p a b,steady d e p a b] at v
  have eq := congrArg (fun w => w[i]?) v
  have g : (code d e p k).length=count d e p k := rfl
  have lt : i<(List.range (count d e p k+5*(i+1))).length := by
    rw [List.length_range];omega
  dsimp only at eq
  unfold words at eq
  rw [List.getElem?_map,List.getElem?_eq_getElem lt,List.getElem_range,
    List.getElem?_append_right (by rw [List.length_map,g];exact l),
    List.getElem?_eq_getElem (by rw [List.length_map,g,List.length_replicate];omega),
    List.getElem_replicate] at eq
  exact Option.some.inj eq

def width (d e : Shape) (p : Plan) (k : Nat) := reach (939+633*count d e p k)

def encode (s : State) (k : Nat) :=
  Feedback.patch Feedback.period (fun _ => -↑(width d e p k)) (fun _ => width d e p k+8)
    (fun _ => row x y p s)

theorem installed (a : d.Total k) (b : e.Total k) (s : State) :
    (encode x y p s k).row []=row x y p s := by
  have h := Resident.silent_tail (silent x y p a b)
  apply Feedback.patched
  · intro i hi
    change i < -↑(width d e p k) at hi
    have lo : 939+633*count d e p k≤width d e p k := by unfold width reach;omega
    have z := h i (by omega)
    rw [Dense.row,if_pos (by omega)] at z
    rw [row,Dense.row,if_pos (by omega),z,Feedback.Five.Dwell.profile,if_pos (by omega),
      Recurrent.ground,if_pos (by omega)]
    simp only [Period.read,Feedback.period,List.length_ofFn,List.get_eq_getElem,
      List.getElem_ofFn,width,reach]
    congr 1
    unfold width reach at hi
    omega
  intro i hi
  change -↑(width d e p k)+↑(width d e p k+8:Nat)≤i at hi
  rw [row,Dense.row,if_neg (by omega),if_neg (by omega)]

theorem uniform (d e : Shape) (p : Plan) :
    ∃ k, ∀ (x : Job d) (y : Job e) (s : State),
      (encode x y p s k).row []=row x y p s ∧
      ((encode x y p s k).data []).length=width d e p k+8 := by
  obtain ⟨u,l⟩ := d.exhausted
  obtain ⟨v,r⟩ := e.exhausted
  have a : d.Total (u+v) := fun f s eq g h t => Nat.lt_of_lt_of_le (l f s eq g h t) (by omega)
  have b : e.Total (u+v) := fun f s eq g h t => Nat.lt_of_lt_of_le (r f s eq g h t) (by omega)
  refine ⟨u+v,fun x y s => ⟨installed x y p a b s,?_⟩⟩
  simp only [encode,Feedback.patch,List.length_ofFn]

def last (d e : Shape) := max d.stop e.stop

theorem available (l : d.m+1≤4) (r : e.m+1≤4) :
    d.Total (last d e) ∧ e.Total (last d e) := by
  have a := Shape.small l
  have b := Shape.small r
  exact ⟨fun f s eq g h t => Nat.lt_of_lt_of_le (a f s eq g h t) (Nat.le_max_left _ _),
    fun f s eq g h t => Nat.lt_of_lt_of_le (b f s eq g h t) (Nat.le_max_right _ _)⟩

theorem effective (l : d.m+1≤4) (r : e.m+1≤4) (s : State) :
    (encode x y p s (last d e)).row []=row x y p s :=
  installed x y p (available l r).1 (available l r).2 s

end Rule30.Two.Reach.Race

import Rule30.BobbinLogicReturnCallsBase25Law

/-! One reusable program entry has three finite obligations. A data
digit may be deposited by either control, or split between them. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Base25.Switch
open HiddenTile.Ivy.Fifo (Word)
open Tail (Program)
set_option Elab.async false
set_option maxRecDepth 24000

def code : Word → Nat
  | [] => 0
  | b::w => 25*code w+weight b

theorem append (x y : Word) : code (x++y)=code x+25^x.length*code y := by
  induction x with
  | nil => simp [code]
  | cons b x ih =>
    rw [List.cons_append,code,code,List.length_cons,Nat.pow_succ,ih,
      Nat.mul_add,Nat.mul_comm (25^x.length) 25,Nat.mul_assoc]
    omega

def board (c : Program) (x y : Word) := turn (loaded c (code x) (code y.reverse))

def width (w : Bool → Word) (m : Mode) := (w (m.getD false)).length

def result (e : Bool) (w : Bool → Word) (f : Bool → Program) (v : Program)
    (cut : Bool → Nat) : Mode → Program
  | none => ⟨[],if e then [] else v.middle++v.last⟩
  | some b =>
      ⟨(f b).middle ++ Reel.ticks 2 (code (w b).reverse - cut b),
        Reel.ticks 2 (cut b) ++ (f b).last⟩

structure Witness where
  clocks : Mode → Trace
  cut : Bool → Nat

def Valid (d : Witness) (e : Bool) (w : Bool → Word) (c : Program)
    (f : Bool → Program) (v : Program) :=
  (∀b,d.cut b≤code (w b).reverse) ∧
  ∀m,Law (d.clocks m) e m (width w m) c (result e w f v d.cut m)

def cost (w : Bool → Word) := max 12 (37*max (w false).length (w true).length - 8)
def standard (w : Bool → Word) : Witness :=
  ⟨fun m => trace m (cost w) (width w m), fun _ => 0⟩
def assemble (e : Bool) (w : Bool → Word) (f : Bool → Program) (v : Program) :=
  compile (cost w) (width w) (result e w f v (standard w).cut)

theorem prepared (e : Bool) (w : Bool → Word) (f : Bool → Program) (v : Program) :
    Valid (standard w) e w (assemble e w f v) f v := by
  have fits : Fits (cost w) (width w) := by
    constructor
    · unfold cost;omega
    intro b
    change 74*(w b).length≤_
    cases b <;> unfold cost <;> omega
  exact ⟨fun _ => Nat.zero_le _,certified (ready fits _) e⟩

variable {d : Witness} {e : Bool} {w : Bool → Word} {c v : Program} {f : Bool → Program}

def span (d : Witness) (m : Mode) := (d.clocks m).a.length

theorem Valid.positive (h : Valid d e w c f v) (m : Mode) : 0<span d m :=
  List.length_pos_iff.mpr (h.2 m).1

theorem Valid.consume (h : Valid d e w c f v) (b : Bool) (x y : Word)
    (a : e=true → y=[]) :
    turns (board c (b::x) y) (span d (some b))=board (f b) x (y++w b) := by
  have g := (h.2 (some b)).run (code x) (code y.reverse)
    (fun z => by rw [a z];rfl)
  have k (n : Nat) : code (w b).reverse+n=code (w b).reverse - d.cut b+n+d.cut b := by
    have := h.1 b
    omega
  rw [board,board,List.reverse_append,append,List.length_reverse]
  rw [k]
  simpa only [loaded,code,count,width,Option.getD_some,Option.isSome_some,if_true,
    result,spare,Reel.ticks_add,List.append_assoc] using g

theorem Valid.flip (h : Valid d false w c f v) (y : Word) :
    turns (board c [] y) (span d none)=board v y.reverse [] := by
  have g := (h.2 none).run 0 (code y.reverse) (by simp)
  simpa only [board,loaded,result,spare,List.append_assoc,
    show Reel.ticks 2 (code [].reverse)=[] by rfl,List.nil_append] using g

def stopped : State := ⟨0,[]⟩

theorem Valid.stop (h : Valid d true w c f v) :
    turns (board c [] []) (span d none)=stopped :=
  (h.2 none).run 0 0 (fun _ => rfl)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Base25.Switch

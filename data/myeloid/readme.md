### Myeloid model and fixed-point data

This directory contains PSBN and fixed-point data from a simple inference case study on blood cell differentiation.
The model is a simple network of 12 variables describing blood cell differentiation, and both the model and data comes from the following two papers:
- [Hierarchical Differentiation of Myeloid Progenitors Is Encoded in the Transcription Factor Network](https://doi.org/10.1371/journal.pone.0022649) (original work)
- [A Method to Identify and Analyze Biological Programs through Automated Reasoning](10.1038/npjsba.2016.10) (follow-up work and case study).

The authors of the original study used a fixed-points dataset derived from experimental biological data and tried to create a fully specified BN model. The model's update rules were created in a semi-manual way. However, since the created model was not able to fit the data, the authors modified the fixed point specification (with a single bit flip).

The two datasets are present in a CSV format:
- `dataset-fps-original-UNSAT.csv` - original fixed-point data incompatible with the fully specified model
- `dataset-fps-adjusted-SAT.csv` - modified fixed-point data compatible with the fully specified model

Then we include several variants of the model for potential testing/analysis. The model files include some version of the model (on the scale between the fully specified model and PSBN with uninterpreted functions) integrated with one of the two datasets in annotations. The binarized data are included as soft constraints with uniform 0.5 weights for now. If you use non-weighted SMT solver, then the results can be compared to Sketchbook's results on the corresponding BN sketch.
- `myeloid-fully-specified-original-states.aeon` - the fully specified BN with original incompatible data; inference should return UNSAT with non-weighted solver (and 0.5 error with weighted one)
- `myeloid-fully-specified-adjusted-states.aeon` - the fully specified BN with adjusted data; inference should return SAT with non-weighted solver (and 0 error with weighted one)
- `myeloid-psbn-original-states.aeon` - PSBN variant with all functions left uninterpreted, integrated with original incompatible data; inference should return SAT (there are still some perfect solutions if we start with uninterpreted functions, probably outside of the solution space the original authors considered)
- `myeloid-psbn-adjusted-states.aeon` -  PSBN variant with all functions left uninterpreted, integrated with adjusted data; inference should return SAT (perfect solutions should include the fully specified model)
- `myeloid-XY-sol-original.aeon` - variants of the model with some functions left uninterpreted and some fully specified to limit the vast amount of solutions. The XY is the number of all solutions as reported by Sketchbook when the model is paired with the `dataset-fps-original-UNSAT.csv` fixed-point data. These files do not contain the data; append the output of `python3 data/convert-data-to-annotations.py data/myeloid/dataset-fps-original-UNSAT.csv` to pair them with it. The number of solutions XY cannot be directly compared to the number of solutions reported by the SMT solver, since the solver does not currently iterate over all individual solutions, only over whole solution classes. However, the number of enumerated solutions (when projected to uninterpreted functions) should be smaller.